```python
from tempfile import NamedTemporaryFile

source = r'''
from collections import Counter
from functools import cache
from itertools import product, islice
import networkx as nx

# A triple is stored as its three lists of column heights. These are
# exactly the partitions of the conjugated triple we want to stretch.
def columns(rows):
    return tuple(sum(x >= j for x in rows) for j in range(1, max(rows, default=0)+1))

def rows(cols, r):
    return tuple(sum(h > i for h in cols) for i in range(r))

def plus(*Bs):
    return tuple(tuple(sorted((h for B in Bs for h in B[k]), reverse=True)) for k in range(3))

def pieri(p,q,j):
    return tuple(tuple(h for h in a if h) for a in ((p,), (q,), (p+q-j,j)))

def repeat_rows(B,M):
    return tuple(tuple(M*h for h in a) for a in B)

def tableaux(B):
    r = max((h for a in B for h in a), default=0)
    L,C,N = (rows(a,r) for a in B)
    if sum(L)+sum(C)!=sum(N) or any(x>y for x,y in zip(L,N)):
        return
    m = sum(x>0 for x in C)
    C = C[:m]
    def walk(i, used, prev, T):
        if i==r:
            if used==C:
                yield T
            return
        need = N[i]-L[i]
        k = min(i+1,m)
        caps = [min(C[j]-used[j], used[j-1]-used[j] if j else need) for j in range(k)]
        tail = [0]*(k+1)
        for j in reversed(range(k)):
            tail[j] = tail[j+1]+caps[j]
        def fill(j, rem, colroom, a):
            if rem>tail[j]:
                return
            if j==k:
                if not rem:
                    v = a+(0,)*(m-k)
                    yield from walk(i+1,tuple(x+y for x,y in zip(used,v)),v,T+(v,))
                return
            hi = min(rem,caps[j],colroom)
            for x in range(max(0,rem-tail[j+1]),hi+1):
                yield from fill(j+1,rem-x,colroom-x+prev[j],a+(x,))
        yield from fill(0,need,L[i-1]-L[i] if i else need,())
    yield from walk(0,(0,)*m,(0,)*m,())

@cache
def count(B,cap=4):
    return sum(1 for _ in islice(tableaux(B),cap))

@cache
def splits(a):
    s = sorted(Counter(a).items(),reverse=True)
    return tuple((tuple(h for (h,m),i in zip(s,ix) for _ in range(i)),
                  tuple(h for (h,m),i in zip(s,ix) for _ in range(m-i)))
                 for ix in product(*(range(m+1) for h,m in s)))

@cache
def factors(B):
    n = len(B[2])
    if not n:
        assert B==((),(),())
        return ()
    for v,w in sorted(splits(B[2]),key=lambda vw:len(vw[0])):
        if not 0<len(v)<=n//2:
            continue
        for a,b in splits(B[0]):
            if len(a)>len(v) or len(b)>len(w):
                continue
            for c,d in splits(B[1]):
                if len(c)>len(v) or len(d)>len(w) or sum(a)+sum(c)!=sum(v):
                    continue
                X,Y=(a,c,v),(b,d,w)
                if count(X,1) and count(Y,1):
                    return factors(X)+factors(Y)
    return (B,)

@cache
def flags(B,r):
    n = len(B[2])
    l,m,v = (rows(a,r) for a in B)
    return n,(l[::-1],m[::-1],tuple(n-z for z in v))

@cache
def arrows(B,C,r):
    n,X = flags(B,r)
    m,Y = flags(C,r)
    e = n*m+sum(x*(y-z) for a,b in zip(X,Y)
                for x,y,z in zip(a,b,b[1:]+(m,)))
    u = int(B==C)-e
    assert u>=0,(B,C,e)
    return u

def eliminate(A,v):
    assert not A[v][v]
    ix=[i for i in range(len(A)) if i!=v]
    return [[A[i][j]+A[i][v]*A[v][j] for j in ix] for i in ix]

def quotient(A,d):
    if not d:
        return 0
    k=len(d)
    graph=nx.DiGraph()
    graph.add_nodes_from(range(k))
    graph.add_edges_from((i,j) for i in range(k) for j in range(k) if A[i][j])
    cc=list(nx.strongly_connected_components(graph))
    if len(cc)>1:
        return sum(quotient([[A[i][j] for j in S] for i in S],[d[i] for i in S])
                   for S in map(sorted,cc))
    if k==1:
        loops=A[0][0]
        return 0 if loops==0 else d[0] if loops==1 else 1+(loops-1)*d[0]**2
    for v in range(k):
        inc=sum(d[i]*A[i][v] for i in range(k))
        out=sum(d[i]*A[v][i] for i in range(k))
        if not A[v][v] and d[v]>=min(inc,out):
            return quotient(eliminate(A,v),d[:v]+d[v+1:])
    # Strongly connected, not an oriented cycle, and Euler inequalities
    # against every vertex simple hold on both sides: generic simple.
    return 1+sum(A[i][j]*d[i]*d[j] for i in range(k) for j in range(k))-sum(x*x for x in d)

def dimensions(b,gs,r):
    m,h=Counter(factors(b)),Counter(x for g in gs for x in factors(g))
    V=sorted(m.keys() | h.keys())
    A=[[arrows(x,y,r) for y in V] for x in V]
    at1=quotient(A,[m[x]+h[x] for x in V])
    threshold=0
    while any(h[x] for x in V):
        v=next((j for j,y in enumerate(V) if h[y] and
                all(not h[x] or not A[i][j] for i,x in enumerate(V))),None)
        if v is None:
            return at1,None,None
        incoming=sum(A[i][v]*m[x] for i,x in enumerate(V))
        x=V[v]
        threshold=max(threshold,-((m[x]-incoming)//h[x]))
        A=eliminate(A,v)
        V.pop(v)
    return at1,quotient(A,[m[x] for x in V]),threshold
'''

with NamedTemporaryFile(mode="w",suffix=".py",prefix="ktt_diagonal_",delete=False) as f:
    f.write(source)
    print("reusable module:",f.name,flush=True)
exec(source)

from itertools import combinations
for r,seed in [
    (7,((5,3,3,1),(5,3,2,1),(9,4,4,3,3))),
    (8,((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3)))
]:
    b=tuple(map(columns,seed))
    assert count(b)==3
    print("seed rank",r,"conjugate",b,"stable summands",sorted(Counter(factors(b)).items()),
          "seed dimension",dimensions(b,(),r)[0],flush=True)
    if r==7:
        for first in [(3,4,2),(3,5,3)]:
            tags=(first,(6,6,5))
            gs=tuple(pieri(*s) for s in tags)
            z=plus(b,*gs)
            print("logged diagonal",tags,"(d(1),d_eventual,sufficient t)",dimensions(b,gs,r),
                  "H1,H2 at t=1 (cap 7)",count(z,7),count(repeat_rows(z,2),7),flush=True)

    gens={}
    for p,q in product(range(r+1),repeat=2):
        for j in range(max(0,p+q-r),min(p,q)+1):
            if p==q==0:
                continue
            g=pieri(p,q,j)
            if count(plus(b,g))==3:
                gens[p,q,j]=g
    print("single survivors excluding zero",len(gens),flush=True)
    for k in (1,2):
        stats=Counter()
        hits=[]
        for tags in combinations(gens,k):
            gs=tuple(gens[s] for s in tags)
            if k>1 and count(plus(b,*gs))!=3:
                continue
            d1,de,t0=dimensions(b,gs,r)
            stats[d1,de]+=1
            if d1>=3:
                hits.append((tags,1,d1))
            elif de is not None and de>=3 and t0<=4:
                t=max(1,t0)
                if count(plus(b,*(gs*t)))==3:
                    hits.append((tags,t,de))
        print("rank",r,"support size",k,"base-three at t=1, grouped by (d1,eventual d):",
              dict(stats),"dimension hits:",hits[:12],"total",len(hits),flush=True)
```
