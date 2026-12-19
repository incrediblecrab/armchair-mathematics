```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Complete the no-clean (5,5), cap-8 slice. Combine the two shore
# profiles with a COMMON permutation of the four extras. For each joint
# profile all edges except those among the 14 outsiders are now fixed.
start=monotonic()
rows=[(1,1,2,2,4),(1,1,2,2,12),(1,1,6,10,12),(1,3,5,6,6),
      (3,3,5,5,6),(3,3,5,6,12),(3,3,5,12,12),(3,5,6,9,10)]
def bits(m):
    m=int(m)
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
pm=[[sum(1<<p[j] for j in bits(m)) for m in range(16)] for p in permutations(range(4))]
def trans(r,cm): return tuple(sorted(cm[x] for x in r))
rr=sorted({trans(r,cm) for r in rows for cm in pm})
roots=sorted({min(tuple(sorted((trans(r,cm),trans(s,cm)))) for cm in pm)
              for r in rows for s in rr})
def matches(xs):
    if not xs: yield (); return
    i,*tail=xs
    yield from matches(tail)
    for j in tail:
        for m in matches([t for t in tail if t!=j]): yield ((i,j),)+m
def internal(row):
    col=[sum(1<<i for i in range(5) if row[i]>>j&1) for j in range(4)]
    colors=[1<<i for i in range(5)]+col+[0]*5
    ok=[]
    for mat in matches([i for i,m in enumerate(row) if m.bit_count()==1]):
        ns=[0]*5
        for a,b in mat: ns[a]|=1<<b; ns[b]|=1<<a
        if all(any(not (x|y)&(1<<a) and not (31&~(1<<a)&~ns[a]&~(x|y))
                   for x,y in combinations(colors,2)) for a in range(5)):
            ok.append(ns)
    assert len(ok)==1
    return ok[0],col
rowdata={r:internal(r) for r in rr}

# Lookup tables for P6 cuts on a six-set with k outsiders. The key
# specifies every already-known edge. Bit m in the result prohibits
# exactly the internal outside-edge pattern m on this six-set.
ij=list(combinations(range(6),2))
P6=[{tuple(sorted(e)) for e in zip(p,p[1:])} for p in permutations(range(6)) if p[0]<p[-1]]
pre={}
for k in (1,2,3,4):
    l=6-k
    known=list(combinations(range(l),2))+[(a,x) for x in range(l,6) for a in range(l)]
    unknown=list(combinations(range(l,6),2))
    tab=np.zeros(1<<len(known),dtype=np.uint64)
    for es in P6:
        key=sum(1<<i for i,e in enumerate(known) if e in es)
        pat=sum(1<<i for i,e in enumerate(unknown) if e in es)
        tab[key]|=np.uint64(1<<pat)
    I=np.array(list(combinations(range(10),l)),dtype=int)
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
    for x in range(k):
        key|=proj[:,J[:,x]]<<(l*(l-1)//2+x*l)
    return np.bitwise_or.reduce(tab[key],axis=0)

V={ij:k+1 for k,ij in enumerate(combinations(range(14),2))}
def E(i,j): return V[min(i,j),max(i,j)]
sub={k:[tuple(map(int,x)) for x in pre[k][2]] for k in pre}
tridx={v:i for i,v in enumerate(sub[3])}
def game(root):
    r,s=root
    g,c=rowdata[r]; h,f=rowdata[s]
    G=[x|992 for x in g]+[31|(x<<5) for x in h]
    M=[1<<i for i in range(10)]+[i|(j<<5) for i,j in zip(c,f)]
    if not all(1<=x.bit_count()<=8 for x in M): return 'incidence',0
    cross=[(a,b) for a in range(5) for b in range(5,10)]
    safe=[[i for i in range(14) if not M[i]&((1<<a)|(1<<b))] for a,b in cross]
    if any(not rs or len(rs)==1 or any(all(M[j]>>a&1 for j in rs) for a in range(10))
           for rs in safe): return 'forced cover',0
    GN=np.array(G); MN=np.array(M)
    if bads(1,GN,MN).any(): return 'one-outsider P6',0
    bad2=bads(2,GN,MN)
    if (bad2==3).any(): return 'both pair values impossible',0
    bad3=bads(3,GN,MN)
    if (bad3==255).any(): return 'all triple values impossible',0
    nvar=len(V); C=[]
    def new():
        nonlocal nvar
        nvar+=1; return nvar
    # Escape x-y-z must be a realizable P3 and avoid some opposite b.
    # Require it for every globally private x, not only the designated ten.
    for x,m in enumerate(M):
        if m.bit_count()!=1: continue
        a=m.bit_length()-1
        same,opp=(31,992) if a<5 else (992,31)
        need=same&~(m|G[a])
        ws=[]
        for y,z in permutations(range(14),2):
            used=M[y]|M[z]
            if x in (y,z) or used&m or need&~used or not (opp&~used): continue
            U=tuple(sorted((x,y,z)))
            es=[E(i,j) for i,j in combinations(U,2)]
            pat=7^(1<<es.index(E(x,z)))
            if int(bad3[tridx[U]])>>pat&1: continue
            if any(int(bad2[v-1])>>(pat>>i&1)&1 for i,v in enumerate(es)): continue
            t=new(); ws.append(t)
            C.extend(([-t,E(x,y)],[-t,E(y,z)],[-t,-E(x,z)]))
        if not ws: return 'no locally consistent escape',0
        C.append(ws)
    for k,bad in ((2,bad2),(3,bad3),(4,bads(4,GN,MN))):
        for U,z in zip(sub[k],bad):
            if not z: continue
            vs=[E(i,j) for i,j in combinations(U,2)]
            for m in bits(z): C.append([-v if m>>j&1 else v for j,v in enumerate(vs)])
    for i,m in enumerate(M):
        card=CardEnc.atmost([E(i,j) for j in range(14) if j!=i],8-m.bit_count(),
                           top_id=nvar,encoding=EncType.seqcounter)
        nvar=card.nv; C.extend(card.clauses)
    # First solve the local escape relaxation. Only build the kernel if
    # needed. Postfixed sets allow arbitrary components, but each reply
    # must stay inside the robber's own component of G-D.
    with Solver(name='cadical195',bootstrap_with=C) as S:
        S.conf_budget(1800); ok=S.solve_limited()
        if ok is False: return 'incompatible local escapes',0
        C.clear()
        def move(i,j):
            if i==j: return True
            if i>j: i,j=j,i
            if j<10: return bool(G[i]>>j&1)
            if i<10: return bool(M[j-10]>>i&1)
            return E(i-10,j-10)
        K={(h,r):new() for h in range(24) for r in range(14)}
        T={(h,r):new() for h in range(24) for r in range(14)}
        for h in range(24):
            C.append([K[h,r] for r in range(14)])
            for r in range(14):
                b=move(h,r+10)
                if b is True: C.append([-K[h,r]])
                elif b is not False: C.append([-K[h,r],-b])
                w=[]
                for t in range(14):
                    if r==t: w.append(K[h,t])
                    else:
                        v=new(); w.append(v)
                        C.extend(([-v,K[h,t]],[-v,E(r,t)]))
                for rs in safe: C.append([-T[h,r]]+[w[t] for t in rs])
                for old in range(24):
                    b=move(h,old)
                    if b is not False: C.append([-K[old,r],T[h,r]]+([] if b is True else [-b]))
        S.append_formula(C)
        stop=min(start+272,monotonic()+1.8); visits=0
        while monotonic()<stop:
            S.conf_budget(700); ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'kernel UNSAT',visits
            pos={v for v in S.get_model() if v>0}
            adj=[0]*24; visits+=1
            for i,j in combinations(range(24),2):
                v=move(i,j)
                if v is True or (v is not False and v in pos):
                    adj[i]|=1<<j; adj[j]|=1<<i
            cuts=set()
            def walk(P,can):
                if len(P)==6:
                    if P[0]<P[-1]:
                        cuts.add(tuple(sorted((1 if j-i>1 else -1)*E(P[i]-10,P[j]-10)
                                  for i,j in ij if min(P[i],P[j])>=10)))
                    return
                nbr=adj[P[-1]]
                for i in bits(can&nbr):
                    walk(P+[i],can&~nbr)
                    if len(cuts)>=250: break
            for i in range(24):
                walk([i],((1<<24)-1)^(1<<i))
                if len(cuts)>=250: break
            if not cuts:
                print("P6-free restricted survivor ONLY",root,adj,flush=True)
                return 'restricted survivor',visits
            for cl in cuts: S.add_clause(cl)
        return 'budget',visits

print("joint shore orbits",len(roots),flush=True)
counts=Counter(); models=0; pending=[]
for j,root in enumerate(roots):
    ans,k=game(root) if monotonic()<start+270 else ('not run',0)
    counts[ans]+=1; models+=k
    if ans in ('budget','not run'): pending.append(j)
print("exact filters",dict(counts),"model visits",models,"pending root indices",pending)
```
