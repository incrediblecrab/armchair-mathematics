```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Cap 9, (5,5). Test ONE shore inducing a matching, with absolutely
# no matching or independence assumption on the opposite shore. A clean
# anchor cannot survive here (it has <=1 internal neighbor and a nonneighbor).
# A nonclean anchor has at most 3-deg_internal extra incidences. Its
# private x requires an induced escape x-y-z missing a and some opposite b.
start=monotonic()
def bits(m):
    m=int(m)
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
def has6(g):
    def go(i,can,k):
        moves=g[i]&can
        if k==1: return bool(moves)
        rest=can&~g[i]
        return any(go(j,rest,k-1) for j in bits(moves))
    return any(go(i,((1<<len(g))-1)^(1<<i),5) for i in range(len(g)))
def extend(g,m):
    return [v|((1<<len(g)) if m>>i&1 else 0) for i,v in enumerate(g)]+[m]

def setup(k):
    mat=((0,1),(2,3))[:k]
    near=[0]*5
    for a,b in mat: near[a]|=1<<b; near[b]|=1<<a
    auto=[]
    for p in permutations(range(5)):
        if {tuple(sorted((p[i],p[j]))) for i,j in mat}==set(mat):
            auto.append([sum(1<<p[j] for j in bits(m)) for m in range(32)])
    partial={()}
    for a in range(5):
        nxt=set()
        for v in partial:
            pad=(0,)*(4-len(v))+v
            for cnt in range(1,4-bool(near[a])):
                for sub in combinations(range(4),cnt):
                    u=list(pad)
                    for j in sub: u[j]|=1<<a
                    nxt.add(tuple(sorted(x for x in u if x)))
        partial=nxt
    profiles=sorted((0,)*(4-len(v))+v for v in partial
                    if v==min(tuple(sorted(tr[x] for x in v)) for tr in auto))
    # A+b+x+y+z induced graph is fully fixed on an escape: b is
    # complete to A and misses x,y,z. This is an exact local P6 test.
    tri=set()
    for a in range(5):
        g=extend(extend(near,31),1<<a)
        for y,z in product(range(32),repeat=2):
            used=y|z
            if used&(1<<a) or (31&~((1<<a)|near[a]|used)): continue
            if not has6(extend(extend(g,y|(1<<6)),z|(1<<7))):
                tri.add((a,y,z))
    return near,profiles,tri

# All P6 constraints with 2,3,4 outside vertices and the other marks in A.
# The other B anchors are NOT modeled by extra forbidden edges.
paths=[{tuple(sorted(e)) for e in zip(p,p[1:])} for p in permutations(range(6)) if p[0]<p[-1]]
pre={}
for k in (2,3,4):
    l=6-k
    known=list(combinations(range(l),2))+[(a,x) for x in range(l,6) for a in range(l)]
    unknown=list(combinations(range(l,6),2))
    tab=np.zeros(1<<len(known),dtype=np.uint64)
    for es in paths:
        key=sum(1<<j for j,e in enumerate(known) if e in es)
        pat=sum(1<<j for j,e in enumerate(unknown) if e in es)
        tab[key]|=np.uint64(1<<pat)
    I=np.array(list(combinations(range(5),l)),dtype=int)
    J=np.array(list(combinations(range(14),k)),dtype=int)
    pre[k]=l,I,J,tab
def bads(k,G,M):
    l,I,J,tab=pre[k]
    sig=np.zeros(len(I),dtype=np.int32)
    for t,(a,b) in enumerate(combinations(range(l),2)):
        sig|=((G[I[:,a]]>>I[:,b])&1)<<t
    proj=np.zeros((len(I),14),dtype=np.int32)
    for a in range(l): proj|=((M[None,:]>>I[:,a,None])&1)<<a
    key=np.broadcast_to(sig[:,None],(len(I),len(J))).copy()
    for x in range(k): key|=proj[:,J[:,x]]<<(l*(l-1)//2+x*l)
    return np.bitwise_or.reduce(tab[key],axis=0)
E={e:j+1 for j,e in enumerate(combinations(range(14),2))}
def edge(x,y): return E[min(x,y),max(x,y)]
edges={k:[tuple(edge(x,y) for x,y in combinations(U,2)) for U in pre[k][2]]
       for k in pre}
jt={tuple(U):j for j,U in enumerate(pre[3][2])}
@lru_cache(None)
def banned(k,t,v):
    return tuple(tuple(-x if m>>j&1 else x for j,x in enumerate(edges[k][t]))
                 for m in bits(v))

# O consists of the five A-private vertices, four extras, then the
# five B-private vertices. Keep all B-to-extra incidences variable.
# Constrain the five opposite private pairs separately; no optional
# roamer edges are used for exclusions. SAT here means only "undecided".
def trial(near,col,tri,seconds):
    M=[1,2,4,8,16]+list(col)+[0]*5
    opts=[[(y,z) for y,z in permutations(range(14),2)
           if a not in (y,z) and (a,M[y],M[z]) in tri] for a in range(5)]
    if not all(opts): return 'no escape trace',0
    G=np.array(near); MN=np.array(M)
    b2=bads(2,G,MN); b3=bads(3,G,MN)
    if (b2==3).any() or (b3==255).any(): return 'inconsistent P6 traces',0
    for a in range(5):
        good=[]
        for y,z in opts[a]:
            idx=jt[tuple(sorted((a,y,z)))]; es=edges[3][idx]
            pat=7^(1<<es.index(edge(a,z)))
            if int(b3[idx])>>pat&1: continue
            if any(int(b2[v-1])>>(pat>>i&1)&1 for i,v in enumerate(es)): continue
            good.append((y,z))
        if not good: return 'no consistent escape',0
        opts[a]=good
    nv=len(E); C=[]
    def new():
        nonlocal nv
        nv+=1; return nv
    def bound(vs,n):
        nonlocal nv
        if n<0: C.append([])
        elif n<len(vs):
            ca=CardEnc.atmost(vs,n,top_id=nv,encoding=EncType.seqcounter)
            nv=max(nv,ca.nv); C.extend(ca.clauses)
    for k,data in ((2,b2),(3,b3),(4,bads(4,G,MN))):
        for j in np.flatnonzero(data): C.extend(banned(k,int(j),int(data[j])))
    inc={(b,i):new() for b in range(5) for i in range(5,9)}
    for b in range(5): bound([inc[b,i] for i in range(5,9)],3)
    for i in range(14):
        extra=[inc[b,i] for b in range(5)] if 5<=i<9 else []
        if extra and not M[i]: C.append(extra)
        bound([edge(i,j) for j in range(14) if j!=i]+extra,9-M[i].bit_count()-int(i>=9))
    def hit(b,i):
        if 5<=i<9: return inc[b,i]
        return i==9+b
    def add(ls):
        if not any(z is True for z in ls): C.append([z for z in ls if z is not False])
    def neg(z):
        return not z if type(z) is bool else -z
    for a,items in enumerate(opts):
        choices=[]
        for y,z in items:
            t=new(); choices.append(t)
            C.extend(([-t,edge(a,y)],[-t,edge(y,z)],[-t,-edge(a,z)]))
            missed=[]
            for b in range(5):
                v,w=hit(b,y),hit(b,z)
                if v is True or w is True: continue
                m=new(); missed.append(m)
                add([-m,neg(v)]); add([-m,neg(w)]); add([m,v,w])
                # b-anchor, a-anchor, private a, y,z is a P5.
                # Any sixth outside vertex must NOT see just one endpoint.
                for s in range(14):
                    if s in (a,y,z) or M[s]>>a&1: continue
                    u=hit(b,s)
                    add([-t,-m,neg(u),edge(a,s),edge(y,s),edge(z,s)])
                    add([-t,-m,u,edge(a,s),edge(y,s),-edge(z,s)])
            C.append([-t]+missed)
        C.append(choices)
    # Exact separation on A+O+each opposite b: induced paths containing
    # two B anchors need not be imposed for an exclusion in this relaxation.
    visits=0
    with Solver(name='cadical195',bootstrap_with=C) as S:
        stop=min(start+267,monotonic()+seconds)
        while monotonic()<stop:
            S.conf_budget(300); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'local UNSAT',visits
            pos={v for v in S.get_model() if v>0}; visits+=1
            g=list(near)
            for i in range(14):
                g=extend(g,M[i]|sum(1<<(5+j) for j in range(i) if edge(i,j) in pos))
            batch=set()
            for b in range(5):
                H=extend(g,31|sum(1<<(5+i) for i in range(14)
                                  if hit(b,i) is True or (type(hit(b,i)) is int and hit(b,i) in pos)))
                def walk(P,can):
                    if len(P)==6:
                        if P[0]<P[-1]:
                            cl=[]
                            for i,j in combinations(range(6),2):
                                x,y=sorted((P[i],P[j]))
                                if x<5: continue
                                v=edge(x-5,y-5) if y<19 else hit(b,x-5)
                                if type(v) is int: cl.append(-v if j==i+1 else v)
                            batch.add(tuple(sorted(cl)))
                        return
                    nb=H[P[-1]]
                    for j in bits(can&nb):
                        walk(P+[j],can&~nb)
                        if len(batch)>=150: break
                for i in range(20):
                    walk([i],((1<<20)-1)^(1<<i))
                    if len(batch)>=150: break
                if len(batch)>=150: break
            if not batch: return 'local model',visits
            for cl in batch: S.add_clause(cl)
    return 'budget',visits

jobs=[]
for k in range(3):
    near,profiles,tri=setup(k)
    fast=[]; rem=[]
    for v in profiles:
        M=[1,2,4,8,16]+list(v)+[0]*5
        if all(any(a not in (y,z) and (a,M[y],M[z]) in tri
                   for y,z in permutations(range(14),2)) for a in range(5)): rem.append(v)
        else: fast.append(v)
    print("matching edges",k,"incidence orbits",len(profiles),"no escape",len(fast),
          "to solve",len(rem),flush=True)
    jobs.append((near,rem,tri))
tot=[Counter() for _ in jobs]; pend=[[] for _ in jobs]; visits=0
for j in range(max(len(rem) for _,rem,_ in jobs)):
    for k,(near,rem,tri) in enumerate(jobs):
        if j>=len(rem): continue
        ans,v=trial(near,rem[j],tri,0.65) if monotonic()<start+266 else ('not run',0)
        tot[k][ans]+=1; visits+=v
        if ans in ('budget','not run','local model'): pend[k].append(rem[j])
print("exact filters",list(map(dict,tot)),"models",visits,
      "unfinished counts",list(map(len,pend)),"first unfinished",[v[:35] for v in pend])
```
