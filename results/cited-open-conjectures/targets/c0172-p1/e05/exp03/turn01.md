```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# i and 3+i are the two vertices on octahedral axis i.
# Face vertex 6+m takes the negative endpoint on axis i iff bit i of m is set.
Q = []
for i,j in combinations(range(3), 2):
    k = 3-i-j
    for s,t in product(range(2), repeat=2):
        m = (s << i) | (t << j)
        Q.append((i+3*s, 6+m, j+3*t, 6+(m | (1 << k))))
P = (0,4,8)
B = tuple(i for i in range(12) if i not in P)
N = [set() for _ in range(14)]
for q in Q:
    for a,b in zip(q, q[1:]+q[:1]):
        N[a].add(b)
        N[b].add(a)
R = sorted(set().union(*(Q[i] for i in P)))
U = sorted(set(range(14))-set(R))
assert len(R)==len(U)==7 and [len(n) for n in N]==[4]*6+[3]*8

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

def words(c, ori=(0,0,0)):
    return tuple(canon(tuple(c[v] for v in Q[i][s:]+Q[i][:s]))
                 for i,s in zip(P,ori))

def rgs(w=()):
    if len(w)==7:
        yield w
    else:
        for i in range(min(3,max(w,default=-1)+1)+1):
            yield from rgs(w+(i,))

# Sandwich the exact relation: upper bound = unrestricted rim assignments;
# lower bound = a single assignment already satisfying the seven original
# off-rim stars AND every possible bare hub. Diagonals only add neighbors.
L = 4**7
c = np.empty((14,L),dtype=np.uint8)
c[U,:] = np.array(list(product(range(4),repeat=7)),dtype=np.uint8).T
bit = np.array([1,2,4,8],dtype=np.uint8)
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
def sees(vertices):
    return pop[np.bitwise_or.reduce(bit[c[list(vertices)]],axis=0)]

upper = {}
lower = {}
outerlower = {i:set() for i in B}
cert = {}
miss = []
for w in rgs():
    c[R,:] = np.array(w,dtype=np.uint8)[:,None]
    t = words(c[:,0].tolist())
    upper.setdefault(t,w)
    ok = np.ones(L,dtype=bool)
    for v in U:
        ok &= sees(N[v]) >= min(3,len(N[v]))
    bad = np.zeros(L,dtype=np.uint16)
    for j,i in enumerate(B):
        bad |= (sees(Q[i])<3).astype(np.uint16) << j
    feasible = ok & (bad==0)
    if feasible.any():
        h = int(np.argmax(feasible))
        a = tuple(map(int,c[:,h]))
        assert all(len({a[x] for x in N[v]})>=min(3,len(N[v])) for v in U)
        assert all(len({a[x] for x in Q[i]})>=3 for i in B)
        cert[w]=a
        lower.setdefault(t,a)
    else:
        miss.append(w)
    for j,i in enumerate(B):
        if (ok & ((bad & (511 ^ (1<<j)))==0)).any():
            outerlower[i].add(t)

print("cells",list(enumerate(Q)),"ports",P,"rim",R,"uncovered",U)
print("global rim orbits",len(cert),"/",len(cert)+len(miss),
      "missing examples",miss[:4])
print("joint triples lower/upper",len(lower),len(upper),
      "outer-specific bounds",[(i,len(outerlower[i])) for i in B])
A,Bw,C,D = [(0,1,0,1),(0,1,0,2),(0,1,2,1),(0,1,2,3)]
EO = ({A,Bw,C},{A,Bw,D})
relevant = {t for t in upper if all(x in {A,Bw,C,D} for x in t)}
print("parity-relevant support",len(relevant & lower.keys()),"/",len(relevant))
print("missing relevant triples",sorted(relevant-lower.keys()))
hist = Counter()
exact = 0
small = None
for ori in product(range(2),repeat=3):
    def oriented(t):
        return tuple(canon(q[s:]+q[:s]) for q,s in zip(t,ori))
    lo = {oriented(t):a for t,a in lower.items()}
    hi = {oriented(t) for t in upper}
    for par in product(range(2),repeat=3):
        def fits(t):
            return all(q in EO[p] for q,p in zip(t,par))
        x = [t for t in lo if fits(t)]
        y = sum(fits(t) for t in hi)
        exact += len(x)==y
        hist[len(x),y]+=1
        if x and (small is None or len(x)<small[0]):
            small=(len(x),ori,par,x[0],lo[x[0]])
print("64 orientation/parity intersections (lower,upper):",sorted(hist.items()),
      "exact",exact,"smallest witness",small)
a = lower.get((A,A,A))
if a:
    masks=lambda ns:sum(1<<color for color in {a[v] for v in ns})
    print("universal AAA coloring in vertex order 0..13",a,
          "off-rim neighbor masks",[masks(N[v]) for v in U],
          "hub neighbor masks in nonport cell order",[masks(Q[i]) for i in B])
print("backgrounds",9*3**8,"oriented parity specifications",9*3**8*64)
```
