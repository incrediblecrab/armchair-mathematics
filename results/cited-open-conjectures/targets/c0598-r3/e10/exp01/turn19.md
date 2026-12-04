```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
def bits(m):
    m = int(m)
    while m:
        t = m & -m
        yield t.bit_length()-1
        m -= t

# Two new obstructions for a clean anchor a, private x, and same-shore
# nonneighbor t. In the hard component Z from turn 5 all vertices miss
# B,t,x,a. For EVERY b, Z is sealed in (G-D)-N[t,b]: x is universal
# in its component there, since t-b-a-x-y-z forbids a shortest failure.
# Any outside boundary y missing some b must therefore see t. If y
# misses x, x-a-b-t-y-z is induced for a neighbor z in Z. Hence y
# sees x. If y is partial on connected Z, b-a-x-y-z-w is induced
# for a boundary edge zw inside Z. Thus y dominates Z, and t,b can
# stay fixed while the roamer walks to y. In the only remaining case
# ALL outside boundary vertices see ALL of B. Now ANY cross-pair
# seals Z, even with its A anchor changing every turn.
#
# Inside that sealed Z the guards can forbid ANY one reply vertex:
# take its A neighbor and switch there in one turn by interchanging
# shores. Test this weaker game (disregard all other guard threats).
# For fixed roamer h' the adversarial reply set must have size >=2.
def single_target(g):
    n=len(g); N=[m|1<<i for i,m in enumerate(g)]
    full=(1<<n)-1; K=[full & ~m for m in N]
    depth=0
    while all(K):
        W=[sum(1<<r for r in range(n) if (N[r]&K[j]).bit_count()>=2)
           for j in range(n)]
        L=K[:]
        for i in range(n):
            for j in bits(N[i]): L[i]&=W[j]
        if L==K: return True,depth
        K=L; depth+=1
    return False,depth

atlas=Counter(); resistant=[]; depths=Counter()
for H in nx.graph_atlas_g():
    if not H or not nx.is_connected(H): continue
    g=[sum(1<<j for j in H[i]) for i in range(len(H))]
    survives,depth=single_target(g)
    atlas[len(g),survives]+=1
    if survives: resistant.append(g)
    else: depths[len(g)]=max(depths[len(g)],depth)
print("one target per turn, connected atlas",dict(sorted(atlas.items())),
      "max synchronous rounds to an empty placement",dict(depths),
      "first resistant adjacency",resistant[:1],flush=True)

# (5,5), cap 9, both shores nonclean. Check the nonmatching shore types
# of maximum internal degree 2. On this branch degree 3 is impossible:
# five cross edges, a private rep, and >=1 extra incidence leave <=2.
# For each anchor a, require an escape from its private x OR an induced
# hole in the region whose nonempty anchor masks lie entirely among a's
# same-shore neighbors. The latter is necessary in the no-escape case:
# keep a guarded and start the roamer at x. If B hits its component Z
# outside N[a,x], switching to such a b leaves each residual component
# dominated by a B-neighbor on its boundary (x-a-b-r-s-u). If no b
# hits Z, a nonneighbor c of a hitting Z is complete to Z (x-a-b-c-r-s).
# In both cases the roamer can walk if sealed; an exit to N[x] is the
# required escape x-y-z. Otherwise Z has only neighbor-colors of a,
# is sealed for fixed a,b, and chordal Z loses to the roamer.
paths=[{tuple(sorted(e)) for e in zip(p,p[1:])} for p in permutations(range(6)) if p[0]<p[-1]]
def has6(g):
    def go(i,can,k):
        moves=g[i]&can
        if k==1: return bool(moves)
        return any(go(j,can&~g[i],k-1) for j in bits(moves))
    return any(go(i,((1<<len(g))-1)^(1<<i),5) for i in range(len(g)))
def ext(g,m):
    return [v|((1<<len(g)) if m>>i&1 else 0) for i,v in enumerate(g)]+[m]

pre={}
edge={e:j+1 for j,e in enumerate(combinations(range(14),2))}
def E(i,j): return edge[min(i,j),max(i,j)]
for k in (2,3,4):
    l=6-k
    known=list(combinations(range(l),2))+[(a,x) for x in range(l,6) for a in range(l)]
    unk=list(combinations(range(l,6),2))
    tab=np.zeros(1<<len(known),dtype=np.uint64)
    for es in paths:
        index=sum(1<<j for j,e in enumerate(known) if e in es)
        pat=sum(1<<j for j,e in enumerate(unk) if e in es)
        tab[index]|=np.uint64(1<<pat)
    I=np.array(list(combinations(range(5),l)),dtype=int)
    J=np.array(list(combinations(range(14),k)),dtype=int)
    edges=[tuple(E(i,j) for i,j in combinations(v,2)) for v in J.tolist()]
    pre[k]=l,I,J,tab,edges
def bads(k,G,M):
    l,I,J,tab,_=pre[k]
    sig=np.zeros(len(I),dtype=np.int32)
    for t,(a,b) in enumerate(combinations(range(l),2)):
        sig|=((G[I[:,a]]>>I[:,b])&1)<<t
    proj=np.zeros((len(I),14),dtype=np.int32)
    for a in range(l): proj|=((M[None,:]>>I[:,a,None])&1)<<a
    key=np.broadcast_to(sig[:,None],(len(I),len(J))).copy()
    for x in range(k): key|=proj[:,J[:,x]]<<(l*(l-1)//2+x*l)
    return np.bitwise_or.reduce(tab[key],axis=0)
@lru_cache(None)
def cutlist(k,j,v):
    es=pre[k][4][j]
    return tuple(tuple(-e if m>>t&1 else e for t,e in enumerate(es)) for m in bits(v))

def profiles(G):
    ps=[p for p in permutations(range(5))
        if all(bool(G[i]>>j&1)==bool(G[p[i]]>>p[j]&1) for i,j in combinations(range(5),2))]
    tr=[[sum(1<<p[j] for j in bits(m)) for m in range(32)] for p in ps]
    layer={()}
    for a in range(5):
        nxt=set()
        for v in layer:
            pad=(0,)*(4-len(v))+v
            for cnt in range(1,4-G[a].bit_count()):
                for js in combinations(range(4),cnt):
                    u=list(pad)
                    for j in js: u[j]|=1<<a
                    nxt.add(tuple(sorted(x for x in u if x)))
        layer=nxt
    return sorted((0,)*(4-len(v))+v for v in layer
                  if v==min(tuple(sorted(t[x] for x in v)) for t in tr))

def ingredients(G):
    escape=set()
    for a in range(5):
        g=ext(ext(G,31),1<<a)
        for y,z in product(range(32),repeat=2):
            used=y|z
            if used&(1<<a) or 31&~((1<<a)|G[a]|used): continue
            if not has6(ext(ext(g,y|(1<<6)),z|(1<<7))): escape.add((a,y,z))
    @lru_cache(None)
    def hole_ok(cycle):
        g=ext(G,31)
        for j,m in enumerate(cycle):
            g=ext(g,m|(1<<(5+j) if j else 0)|(1<<6 if j==len(cycle)-1 else 0))
        return not has6(g)
    def choices(col):
        M=[1,2,4,8,16]+list(col)+[0]*5
        choices=[]
        for a in range(5):
            es=[(y,z) for y,z in permutations(range(14),2)
                if a not in (y,z) and (a,M[y],M[z]) in escape]
            R=[i for i,m in enumerate(M) if m and not m&~G[a]]
            holes=[]
            if len(R)>=4 and not any(all(M[i]>>c&1 for i in R) for c in bits(G[a])):
                for k in (4,5,6):
                    for U in combinations(R,k):
                        for rest in permutations(U[1:]):
                            if rest[0]>rest[-1]: continue
                            h=(U[0],)+rest; v=tuple(M[i] for i in h)
                            key=min(s[j:]+s[:j] for s in (v,v[::-1]) for j in range(k))
                            if hole_ok(key): holes.append(h)
            if not es and not holes: return None
            choices.append((es,holes))
        return M,choices
    return choices

def trial(G,M,opts,seconds):
    gn=np.array(G); mn=np.array(M)
    C=[]; nv=91
    def new():
        nonlocal nv
        nv+=1; return nv
    def add(ls):
        if not any(z is True for z in ls): C.append([z for z in ls if z is not False])
    def neg(v): return not v if type(v) is bool else -v
    def bound(vs,n):
        nonlocal nv
        if n<0: C.append([])
        elif n<len(vs):
            ca=CardEnc.atmost(vs,n,top_id=nv,encoding=EncType.seqcounter)
            nv=max(nv,ca.nv); C.extend(ca.clauses)
    for k in (2,3,4):
        data=bads(k,gn,mn)
        for j in np.flatnonzero(data): C.extend(cutlist(k,int(j),int(data[j])))
    inc={(b,i):new() for b in range(5) for i in range(5,9)}
    def hit(b,i): return inc[b,i] if 5<=i<9 else i==9+b
    for b in range(5):
        vs=[inc[b,i] for i in range(5,9)]
        C.append(vs)  # explicitly on the both-shores-nonclean branch
        bound(vs,3)
    for i in range(14):
        extra=[inc[b,i] for b in range(5)] if 5<=i<9 else []
        if extra and not M[i]: C.append(extra)
        bound([E(i,j) for j in range(14) if j!=i]+extra,9-M[i].bit_count()-int(i>=9))
    for a,(es,holes) in enumerate(opts):
        choices=[]
        for h in holes:
            t=new(); choices.append(t)
            for i,j in combinations(range(len(h)),2):
                v=E(h[i],h[j])
                C.append([-t,v if j-i in (1,len(h)-1) else -v])
            for b,s in product(range(5),h): add([-t,neg(hit(b,s))])
        for y,z in es:
            t=new(); choices.append(t)
            C.extend(([-t,E(a,y)],[-t,E(y,z)],[-t,-E(a,z)]))
            missed=[]
            for b in range(5):
                v,w=hit(b,y),hit(b,z)
                if v is True or w is True: continue
                m=new(); missed.append(m)
                add([-m,neg(v)]); add([-m,neg(w)]); add([m,v,w])
                for s in range(14):
                    if s in (a,y,z) or M[s]>>a&1: continue
                    u=hit(b,s)
                    add([-t,-m,neg(u),E(a,s),E(y,s),E(z,s)])
                    add([-t,-m,u,E(a,s),E(y,s),-E(z,s)])
            C.append([-t]+missed)
        C.append(choices)
    visits=0
    with Solver(name='cadical195',bootstrap_with=C) as S:
        stop=min(start+268,monotonic()+seconds)
        while monotonic()<stop:
            S.conf_budget(300); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits
            pos={v for v in S.get_model() if v>0}
            core=list(G); visits+=1
            for i in range(14):
                core=ext(core,M[i]|sum(1<<(5+j) for j in range(i) if E(i,j) in pos))
            cuts=set()
            for b in range(5):
                H=ext(core,31|sum(1<<(5+i) for i in range(14) if
                      hit(b,i) is True or (type(hit(b,i)) is int and hit(b,i) in pos)))
                def walk(path,can):
                    if len(path)==6:
                        if path[0]<path[-1]:
                            cl=[]
                            for i,j in combinations(range(6),2):
                                x,y=sorted((path[i],path[j]))
                                if x<5: continue
                                v=E(x-5,y-5) if y<19 else hit(b,x-5)
                                if type(v) is int: cl.append(-v if j==i+1 else v)
                            cuts.add(tuple(sorted(cl)))
                        return
                    nb=H[path[-1]]
                    for j in bits(can&nb):
                        walk(path+[j],can&~nb)
                        if len(cuts)>=160: break
                for i in range(20):
                    walk([i],((1<<20)-1)^(1<<i))
                    if len(cuts)>=160: break
                if len(cuts)>=160: break
            if not cuts: return 'local model only',visits
            for cl in cuts: S.add_clause(cl)
    return 'budget',visits

types=[]
for H in nx.graph_atlas_g():
    if len(H)==5 and max(dict(H.degree()).values())==2:
        G=[sum(1<<j for j in H[i]) for i in range(5)]
        types.append((H.number_of_edges(),G))
types.sort(reverse=True)
for ne,G in types:
    if monotonic()>start+264:
        print("not run shore",G); continue
    pp=profiles(G); choose=ingredients(G); C=Counter(); visits=0; pending=[]
    for i,col in enumerate(pp):
        if monotonic()>start+266:
            C['not run']+=len(pp)-i; break
        obj=choose(col)
        if obj is None: C['no local witness']+=1; continue
        ans,v=trial(G,*obj,.65)
        C[ans]+=1; visits+=v
        if ans!='UNSAT': pending.append(col)
    print("shore adjacency",G,"incidence orbits",len(pp),"outcomes",dict(C),
          "model visits",visits,"first unfinished",pending[:5],flush=True)
```
