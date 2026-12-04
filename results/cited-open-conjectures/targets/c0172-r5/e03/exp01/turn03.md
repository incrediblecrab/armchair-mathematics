```python
from functools import cache, reduce
from itertools import product
from operator import or_
from collections import Counter
import numpy as np

def edge(i,j):
    i,j = sorted((i,j))
    return 1 << (j*(j-1)//2+i)

@cache
def relabel(g,L):
    return sum(edge(L[i],L[j]) for j in range(len(L)) for i in range(j) if g & edge(i,j))

@cache
def disks(b,t):
    if b == 2:
        return (1,) if t == 0 else ()
    root = edge(0,b-1)
    out = [g|root for g in disks(b+1,t-1) if not g&root] if t else []
    for k in range(1,b-1):
        for u in range(t+1):
            L = tuple(range(k+1))+tuple(range(b,b+u))
            R = tuple(range(k,b))+tuple(range(b+u,b+t))
            A = [relabel(g,L) for g in disks(k+1,u)]
            B = [relabel(g,R) for g in disks(b-k,t-u)]
            out.extend(x|y|root for x in A for y in B)
    assert len(out)==len(set(out))
    return tuple(out)

pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
def lookup(mid,end):
    # Middle already sees 0,end; endpoint already sees mid. At the endpoint
    # retain the identity of a unique extra color in the local cyclic frame.
    T = np.empty((16,16),dtype=np.uint8)
    other = [0,1+mid%3,1+(mid+1)%3]
    for M,E in product(range(16),repeat=2):
        z = E & ~(1<<mid)
        e = 4 if z.bit_count()>=2 else 1+other.index(z.bit_length()-1) if z else 0
        T[M,E] = 5*int(bool(M & ~(1 | (1<<end))))+e
    return T

def weaker(x):
    m,e = divmod(x,5)
    return [5*a+b for a in range(m+1) for b in (range(5) if e==4 else {0,e})]
down = [sum(1<<(10*a+b) for a,b in product(weaker(i),weaker(j)))
        for i,j in product(range(10),repeat=2)]
groups = {}
freq = Counter()
nonempty = Counter()
for b,t in product((5,6,7),range(4)):
    G = np.array(disks(b,t),dtype=np.int64)
    n = b+t
    N = np.zeros((len(G),n),dtype=np.int16)
    for j in range(n):
        for i in range(j):
            a = ((G >> (j*(j-1)//2+i)) & 1).astype(np.int16)
            N[:,i] |= a<<j
            N[:,j] |= a<<i
    off = list(range(3,b-2))+list(range(b,n))
    D = np.array(list(product(range(4),repeat=len(off))),dtype=np.uint8)
    S = [[] for _ in G]
    for s in range(3):
        ml,mr,el,er = 1,2,1+s,1+(1+s)%3
        X = np.zeros((n,len(D)),dtype=np.uint8)
        X[[0,1,2,b-2,b-1]] = np.array([0,ml,el,er,mr],dtype=np.uint8)[:,None]
        if off:
            X[off] = D.T
        bit = np.uint8(1)<<X
        seen = np.zeros((1<<n,len(D)),dtype=np.uint8)
        for i in range(n):
            seen[1<<i:2<<i] = seen[:1<<i] | bit[i]
        req = np.array([min(3,i.bit_count()) for i in range(1<<n)],dtype=np.uint8)
        passed = pop[seen] >= req[:,None]
        TL,TR = lookup(ml,el),lookup(mr,er)
        for r,A in zip(S,N):
            ok = passed[A[off]].all(axis=0) if off else slice(None)
            L = TL[seen[A[1]],seen[A[2]]]
            R = TR[seen[A[b-1]],seen[A[b-2]]]
            vals = np.unique((10*L+R)[ok])
            r.append(reduce(or_,(down[v] for v in vals),0))
    for g,sig in zip(G.tolist(),map(tuple,S)):
        f = int(bool(g&edge(0,2))),int(bool(g&edge(0,b-2)))
        groups.setdefault((f,sig),(b,t,g))
        freq[f,sig] += 1
        nonempty[sum(map(bool,sig))] += 1

mins = []
for f in product(range(2),repeat=2):
    K = sorted((S for F,S in groups if F==f),key=lambda S:sum(x.bit_count() for x in S))
    keep = []
    for S in K:
        if not any(all((a&b)==a for a,b in zip(T,S)) for T in keep):
            keep.append(S)
    mins.extend((f,S,groups[f,S]) for S in keep)
    print("chords",f,"distinct/minimal",len(K),len(keep),"all-zero frequency",freq[f,(0,0,0)])
print("number of feasible templates per sector",sorted(nonempty.items()),flush=True)

H = np.zeros((10,10),dtype=bool)
for x,y in product(range(10),repeat=2):
    m,e = divmod(x,5)
    p,q = divmod(y,5)
    H[x,y] = (m or p) and (e==4 or q==4 or (e and q and e!=q))

@cache
def matrix(s):
    return np.array([bool((s>>i)&1) for i in range(100)]).reshape(10,10)
@cache
def closing(a,b):
    if not a or not b:
        return 0
    M = (H @ matrix(a) @ H @ matrix(b) @ H).T
    return int.from_bytes(np.packbits(M.ravel(),bitorder="little").tobytes(),"little")

def simple(f,g):
    return not(f[1] and g[0])
mins.sort(key=lambda z:sum(x.bit_count() for x in z[1]))
ncheck = nfail = 0
examples = []
tested = mins if len(mins)<=100 else mins[:100]
for f,A,oa in tested:
    for g,B,ob in tested:
        if not simple(f,g):
            continue
        masks = [closing(a,b) for a,b in zip(A,B)]
        for h,C,oc in tested:
            if not(simple(g,h) and simple(h,f)):
                continue
            ncheck += 1
            if not any(x&y for x,y in zip(masks,C)):
                nfail += 1
                if len(examples)<4:
                    examples.append((oa,ob,oc))
print("minimal sectors used/total",len(tested),len(mins),
      "simple ordered joins",ncheck,"without a three-template witness",nfail)
print("first unresolved triples (b,t,edge bits):",examples)
```
