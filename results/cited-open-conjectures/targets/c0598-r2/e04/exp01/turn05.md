```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v

def add(H,A):
    n=len(H)
    return tuple(s|(((A>>i)&1)<<n) for i,s in enumerate(H))+(A,)

def has_path(H,k):
    U=(1<<len(H))-1
    def grow(v,av,steps):
        cand=av&H[v]
        if steps==1:
            return bool(cand)
        return any(grow(w,av&~(H[v]|1<<w),steps-1) for w in bits(cand))
    return any(grow(v,U^(1<<v),k-1) for v in range(len(H)))

def comps(H):
    rest=(1<<len(H))-1
    while rest:
        seen=q=rest&-rest
        while q:
            v=q&-q
            q^=v
            a=H[v.bit_length()-1]&~seen
            q|=a
            seen|=a
        yield seen
        rest^=seen

def win1(H,T):
    D=[s|1<<i for i,s in enumerate(H)]
    moves=[tuple(bits(s)) for s in D]
    safe=[T&~m for m in D]
    E=safe[:]
    while all(E):
        B=[]
        for m in E:
            a=0
            for v in bits(m):
                a|=D[v]
            B.append(a&T)
        F=[]
        for s,ds in zip(safe,moves):
            for i in ds:
                s&=B[i]
            F.append(s)
        if F==E:
            return False
        E=F
    return True

def restricted2(H,nr):
    n=len(H)
    U=(1<<nr)-1
    N=[s|1<<i for i,s in enumerate(H)]
    dest=[list(bits(m)) for m in N]
    v=np.array([U&~a for a in N],dtype=np.uint32)
    safe=v[:,None]&v[None,:]
    exp=np.zeros(1<<nr,dtype=np.uint32)
    for i in range(nr):
        exp[1<<i:2<<i]=exp[:1<<i]|(N[i]&U)
    E=safe.copy()
    t=1
    while True:
        opening=np.argwhere(E==0)
        if len(opening):
            return t,tuple(map(int,opening[0]))
        B=exp[E]
        F=np.stack([np.bitwise_and.reduce(B[d],axis=0) for d in dest])
        F=safe&np.stack([np.bitwise_and.reduce(F[:,d],axis=1) for d in dest],axis=1)
        if np.array_equal(F,E):
            return 0,None
        E=F
        t+=1

R=tuple(int(x,16) for x in "1f80 2e60 3550 38b0 e0c 150a 1886 2449 2825 3013 b7 15b 26d 38e".split())
types=tuple(int(x,16) for x in "3c00 f 2071 1192 aa4 748".split())
assert not has_path(R,6) and restricted2(R,14)[0]==0
def position(coll):
    H=R
    for A in coll:
        H=add(H,A)
    return add(H,((1<<len(coll))-1)<<14)

print("Petersen-rooted survivor degrees:",[s.bit_count() for s in R])
live={frozenset()}
outcomes=Counter()
proofs=[]
for size in range(1,len(types)+1):
    for sub in combinations(types,size):
        S=frozenset(sub)
        if not all(S-{x} in live for x in S):
            continue
        t,opening=restricted2(position(sub),14)
        outcomes[size,t]+=1
        if t:
            proofs.append((tuple(hex(x) for x in sub),t,opening))
        else:
            live.add(S)
print("Minimal collection screening (collection size, capture turns; 0=evasion):",sorted(outcomes.items()))
print("Winning minimal collections, turns, cop positions (R first, entrances in stated order, g last):",proofs)
stages=Counter()
survivors=[]
for mult in combinations_with_replacement(types,7):
    stages["all"]+=1
    if any(R[i].bit_count()+sum(A>>i&1 for A in mult)>7 for i in range(14)):
        continue
    stages["degree feasible"]+=1
    if frozenset(mult) not in live:
        continue
    stages["resistant"]+=1
    if any(i!=j and not (R[i]&~(R[j]|1<<j)) and
           not any((A>>i&1) and not (A>>j&1) for A in mult)
           for i in range(14) for j in range(14)):
        continue
    stages["residual folds split"]+=1
    survivors.append(tuple(hex(a) for a in mult))
print("Seven nonempty entrances, repetition allowed:",dict(stages),"survivors:",survivors[:8],flush=True)

# For the remaining cases, choose a maximum-INTERNAL-degree h of R and
# enumerate S=R-N_R[h]. A guard h leaves only one mobile cop inside R.
# Since |S|<=7, at most one S-component can resist that cop.
atlas=nx.graph_atlas_g()
for n,d in ((13,8),(13,7),(13,6),(14,7),(14,6)):
    s=n-1-d
    counts=Counter()
    hist=Counter()
    largest=[]
    for graph in atlas:
        if len(graph)!=s:
            continue
        H=tuple(sum(1<<j for j in graph[i]) for i in range(s))
        if has_path(H,6) or max(a.bit_count() for a in H)>d:
            continue
        Tlist=[C for C in comps(H) if not win1(H,C)]
        if not Tlist:
            continue
        assert len(Tlist)==1
        T=Tlist[0]
        counts["with resistant component"]+=1
        allowable=[]
        nonwinning=[]
        for A in range(1<<s):
            if 1+A.bit_count()>d or any(H[v].bit_count()==d for v in bits(A)):
                continue
            J=add(H,A)
            J=add(J,1<<s)
            if has_path(J,6):
                continue
            allowable.append(A)
            if not win1(J,T):
                nonwinning.append(A)
        counts["P6-free single types"]+=len(allowable)
        counts["resistant single types"]+=len(nonwinning)
        if any(not any(A&C for A in nonwinning) for C in comps(H)):
            continue
        counts["connectable templates"]+=1
        hist[len(nonwinning)]+=1
        largest.append((len(nonwinning),nx.to_graph6_bytes(graph,header=False).strip().decode()))
    print("R-order/internal max degree/S-order",n,d,s,dict(counts),
          "connectable templates by #types (incl empty):",sorted(hist.items()),
          "largest (count,graph6):",sorted(largest,reverse=True)[:3],flush=True)
```
