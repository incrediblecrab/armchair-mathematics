```python
from itertools import product, combinations, permutations
from collections import Counter
from functools import lru_cache
from math import factorial, prod, comb
import networkx as nx

# Before selecting cells, test exact linear consequences of the 120-swap
# equations on each individual 240-by-240 permutation matrix.
@lru_cache(None)
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((i,) + r for i in range(min(n, cap), 0, -1)
                 for r in parts(n-i, i))

@lru_cache(None)
def chi(lam, typ):
    if not typ:
        return int(not lam)
    # Beta numbers: removing a k-hook moves one bead down k empty steps
    # in value; its height is the number of beads strictly between.
    b = tuple(x + len(lam)-1-i for i, x in enumerate(lam))
    k = typ[0]
    v = 0
    for i, x in enumerate(b):
        y = x-k
        if y < 0 or y in b:
            continue
        d = sorted(b[:i]+b[i+1:]+(y,), reverse=True)
        mu = tuple(t for j,a in enumerate(d) if (t := a-len(d)+1+j))
        v += (-1)**sum(y < a < x for a in b) * chi(mu, typ[1:])
    return v

def cyc(p):
    rem = set(range(len(p)))
    out = []
    while rem:
        j = next(iter(rem))
        s = 0
        while j in rem:
            rem.remove(j)
            s += 1
            j = p[j]
        out.append(s)
    return tuple(sorted(out, reverse=True))

H = set()
for a,b,c,d in product(range(7), repeat=4):
    if (a*d-b*c)%7 != 1:
        continue
    pts = [(i,1) for i in range(7)] + [(1,0)]
    H.add(tuple(7 if not (v := (c*x+d*y)%7) else
                ((a*x+b*y)*pow(v,-1,7))%7 for x,y in pts))
ht = Counter(map(cyc,H))
assert len(H)==168
def size(t):
    return factorial(sum(t))//prod(i**k*factorial(k) for i,k in Counter(t).items())
def content(t):
    return sum(j-i for i,r in enumerate(t) for j in range(r))

t8 = parts(8)
w = {}
for m in t8:
    z = sum(n*chi(m,t) for t,n in ht.items())
    h,r = divmod(z,168)
    assert r==0
    if h:
        w[m]=h*chi(m,(1,)*8)
assert sum(w.values()) == 240
zero = [l for l in parts(16) if content(l)==0]
print("half cycle census:", sorted(ht.items()))
print("coset-space dimensions:", w)
print("zero transposition eigenvalue shapes:", zero)

# LR branching multiplicities by character inner product on S8 x S8.
# A missing pair forces its whole matrix block to vanish on every split:
# central projections for S8 x S8 preserve splits, while the global
# transposition sum is invertible off the content-zero shapes (apart
# from the constant and parity terms in the inhomogeneous equation).
import numpy as np
W = np.array([[size(t)*chi(m,t) for t in t8] for m in w], dtype=object)
allowed = np.zeros((len(w),len(w)),dtype=bool)
names = list(w)
for l in zero:
    C = np.array([[chi(l,tuple(sorted(s+t,reverse=True))) for t in t8]
                  for s in t8],dtype=object)
    lr = W @ C @ W.T
    assert all(v>=0 and v%factorial(8)**2==0 for v in lr.flat)
    allowed |= np.asarray(lr!=0,dtype=bool)
for m in [(8,), (1,)*8]:
    allowed[names.index(m),names.index(m)] = True
G = nx.DiGraph()
for i,m in enumerate(names):
    G.add_edge("s",("L",i),capacity=w[m])
    G.add_edge(("R",i),"t",capacity=w[m])
    ns = [names[j] for j in range(len(names)) if allowed[i,j]]
    for n in ns:
        G.add_edge(("L",i),("R",names.index(n)),capacity=241)
    print("shape",m,"dimension",w[m],"can pair with",ns)
flow, (U,V) = nx.minimum_cut(G,"s","t")
print("max compatible rank bound:",flow,"of 240")
if flow<240:
    print("deficient left shapes:",[m for i,m in enumerate(names) if ("L",i) in U])

def rotate(s):
    return frozenset((i+1)%15 if i<15 else 15 for i in s)
seen=set()
orbits=Counter()
for t in combinations(range(16),8):
    s=frozenset(t)
    if s in seen:
        continue
    k=0
    while s not in seen:
        seen.add(s)
        k+=1
        s=rotate(s)
    orbits[k]+=1
print("Singer split orbit lengths:",dict(orbits))
print("putative center count:",comb(16,8)*240*168**2,"target:",factorial(14))
```
