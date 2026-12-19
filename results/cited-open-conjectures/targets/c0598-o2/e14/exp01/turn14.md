```python
from itertools import combinations as cb, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent proof search: no SAT, no merging vertices with equal traces.
# For every branch, append an actual vertex to the SAME induced graph.
# A cop move with an already available safe reply is conceded to the robber.
def bits(m):
    while m:
        h=m&-m; yield h.bit_length()-1; m^=h

def seed(e,t):
    E=[(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),(3,4),(3,5),(3,6),(3,7)]
    E += [p for i,p in enumerate(((5,6),(5,7),(6,7))) if e>>i&1]
    if t is not None:
        E += [(0,8),(3,8)]+[(j,8) for i,j in enumerate((4,6,7)) if t>>i&1]
    A=[0]*(8+(t is not None))
    for a,b in E:A[a]|=1<<b; A[b]|=1<<a
    return tuple(A)

one={}
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    edges={tuple(sorted(q)) for q in zip(p,p[1:])}
    a=sum((q in edges)<<h for h,q in enumerate(cb(range(5),2)))
    b=sum(((j,5) in edges)<<j for j in range(5))
    one.setdefault(a,set()).add(b)

def p6(A):
    def dfs(z,ban,d):
        return d==6 or any(dfs(q,ban|A[z]|(1<<q),d+1) for q in bits(A[z]&~ban))
    return any(dfs(z,1<<z,1) for z in range(len(A)))

@lru_cache(None)
def tables(n):
    v=(1<<(1<<n))-1
    Y=tuple((v//((1<<(1<<i))+1))<<(1<<i) for i in range(n))
    w=bytearray(1<<max(0,n-3))
    for t in range(1,1<<n):
        if t.bit_count()<=11:w[t>>3]|=1<<(t%8)
    return int.from_bytes(w,"little"),Y

@lru_cache(14000)
def forb(n,p,e):
    _,Y=tables(n);v=0
    for t in one[e]:
        b=-1
        for i,j in enumerate(p):b &= Y[j] if t>>i&1 else ~Y[j]
        v |= b
    return v

def feasible(A):
    n=len(A);g,Y=tables(n)
    B=A[3]&A[2]&~(A[0]|A[1])
    U=A[3]&~(A[0]|A[1]|A[2])
    newB=Y[3]&Y[2]&~(Y[0]|Y[1])
    newU=Y[3]&~(Y[0]|Y[1]|Y[2])
    for i in bits(B):g &= ~(newU&~Y[i])
    for i in bits(U):g &= ~(newB&~Y[i])
    for z,a in enumerate(A):
        if a.bit_count()==11:g &= ~Y[z]
    for p in cb(range(n),5):
        e=sum(((A[i]>>j)&1)<<h for h,(i,j) in enumerate(cb(p,2)))
        if e in one:g &= ~forb(n,p,e)
    return g

def extend(A,t):
    n=len(A)
    return tuple(a|((t>>j&1)<<n) for j,a in enumerate(A))+(t,)

def search(A,roots,deadline,stats):
    stats['nodes']+=1
    n=len(A);stats['maxn']=max(stats['maxn'],n)
    if n>15 or monotonic()>=deadline:
        return '?'
    C=[a|1<<j for j,a in enumerate(A)]
    patch=15|A[3]
    needs=set()
    for D,z in roots:
        for F in product(*(bits(C[c]&patch) for c in D)):
            a,b,c=F
            if C[z]&~(C[a]|C[b]|C[c]):continue
            needs.add((z,tuple(sorted(F))))
    if not needs:
        stats['covered']+=1
        return 'R'
    g=feasible(A); _,Y=tables(n)
    best=None
    for z,(a,b,c) in sorted(needs):
        r=g&Y[z]&~(Y[a]|Y[b]|Y[c])
        k=r.bit_count()
        if k==0:
            stats['leaves']+=1
            return 'U'
        if best is None or k<best[0]:best=k,r
    pending=False
    for t in bits(best[1]):
        val=search(extend(A,t),roots,deadline,stats)
        if val=='R':return val
        if val=='?':pending=True
        if monotonic()>=deadline:return '?'
    return '?' if pending else 'U'

start=monotonic();cases=[]
for e in range(8):
    for t in (range(8) if e&2 else [None]):
        A=seed(e,t)
        if not p6(A):cases.append((e,t))
assert len(cases)==14
print("Direct shared-graph branching, safe replies required only from the distinguished states.",flush=True)
for ix,(e,t) in enumerate(cases):
    A=seed(e,t)
    roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]
    if t is not None:roots.append(((1,2,5),8))
    stats=Counter()
    val=search(A,roots,min(start+273,monotonic()+13),stats)
    print(e,t,val,dict(stats),flush=True)
print("U=full subtree excluded; R=only the one-step requirements met; ?=time/order cutoff.",
      "elapsed",round(monotonic()-start,2))
```
