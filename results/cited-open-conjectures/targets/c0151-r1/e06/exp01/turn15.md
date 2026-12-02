```python
# Solver-free verification. Check every K4-free extension of the 7-vertex
# atlas, without canonicalizing or discarding any 8-vertex extension.
from base64 import b64decode
from zlib import decompress
from hashlib import sha256
from fractions import Fraction as F
from itertools import combinations as C, permutations, product
from math import gcd, lcm, comb
from functools import reduce
import numpy as np
import networkx as nx
import sympy as S

blob = """eNotldex60gMRBMa1YU3+Se2B3z7xRI5AzTaQFmdle+nHm7ySnzSnmrp7tOorn4uYR3vZzb7PVdsijsxtXrvcvYvPYoaL9d8hK+W6u8XqpE8O2PrmXVR2EdVh0dp2Z2R2LkGaRGv1pujYtr+NsNs32/XzCT/FHTim9ovlS+jm+39Z9VuCqpIXtC/fOvQqs9K5HNNTZunVXtNb8TyGbX+i26/gcSMTz0JGu0G3qNKBceZVCafJQMMPInfdBZg8qdW2oDsvTmqJbiYXPErugrGpxOQ9ToCKo6PWeaykcxrnekujxH2yJJh9J9bK7jUzaLv0DDqQRfpXkGflBR4jPXjWC0g9g0t5kMMCjQL8C0k8IoTEq8r+cShOKEKAZeT3t32BkaP78g2uA5IlqZ0G2d+qyX5qqziGHbReGcHbiz00FsW2t5WcslEofSZMiPTRITIa5WmLZqvUWTgFxDDpxNvWo5I7UOFEia1RwAiUkHSrtDOcJOZj1YRnQ9gtsKndKC+yeC0c2GE7qd+8eIMmAcJZxf9PBR931TExj9Do9IBlxHlVBeVrrhWUE7dscohQU29CfkFFsXzxUW8LXd9wOvQ5Sn0x6hanyLMg4ciapTuijZ6uiavwWgN9fnQNOIiSSj+WQVT8IQFzGcXE0wEK4SnP3bLTnwAWL+bVo5XPHHz+0GFbZxzP+UEPJ/1Mvhvrkm8DccQELPUvIRMM1xWkxD6B+IHFDYq4Bvcd24z2URxDqGN7vhhhQbrvI9E+QtBXSlidsbtsxpJYKw+Hc8KzBUx52pWTo0pWPePqHbmN6wXzcl+n53dv3pOJfeXJ/ep4vsV4DX1MpdmuJM034gVH6JL0bxbOVj4F46mzLwYrR6KRCPYpdDnIWfKhRMf61HLC72UowP6zuWPvsj9v5VZInQov5XkLCkijQrk4qyCs3lOcor8syPOr2yOuqT8khqsRNuT+WDiZMxRiHHNsGCeN2Edg2PJCxWkloftH2Q3W4DAISFTJauY6mHwdCUTvZA6j7Pt9WWbs2Mgd8T/sMZFsIjieQNerlMf3By/ke3i9fFin+V8vQYD6yffXMRQR5WdgHnvANeoFQenieGx6mwG/LJjOGTI98VUyB78saP/mKVv4Rd1LiX8o3B1Ss6hhkswLIwOVLPEb/P/gn2NUxnNP+I5zN5uGMYU8EeVTNR2/qnOBIF7/q0OtsB5d+RUYBwz/Q/Rv2UA"""
raw = decompress(b64decode(blob))
assert sha256(raw).hexdigest() == "4e567ee8fe7491c6c480229a1bcb23b0c2cfe55c206a20adf542166f5a63986f"
z = [F(x)/10000 for x in raw.decode("ascii").split(",")]
assert len(z) == 230
qden = lcm(*(x.denominator for x in z))
zi = iter(z)

y,t = S.symbols("y t")
H = -(1+y)**2*(2*y**4-7*y**3-4*y**2+40*y-45)/45
fc = [int(S.expand(45*y*y*H).coeff(y,k)) for k in range(9)]
assert fc == [0,0,45,50,-31,-25,16,3,-2]
def bern(g,a,b):
    g = S.Poly(S.cancel(g).subs(y,a+(b-a)*t),t)
    return [sum(g.nth(j)*S.Rational(comb(i,j),comb(g.degree(),j)) for j in range(i+1))
            for i in range(g.degree()+1)]
for g,ends in [(45*H/(1+y)**2,[-F(3,2),0]),(45*(H-1)/(y*(2-y)),[0,1,F(3,2),2])]:
    minima = [min(bern(g,a,b)) for a,b in zip(ends,ends[1:])]
    assert min(minima)>0
    print("majorant factor: interval Bernstein minima",minima)

e5 = list(C(range(5),2))
bi = {e:1<<i for i,e in enumerate(e5)}
def rel(m,p):
    return sum(bi[tuple(sorted((p[i],p[j])))] for i,j in e5 if m & bi[i,j])
def orbit(m):
    return {rel(m,(0,1)+p) for p in permutations((2,3,4))}
def tri_color(c):
    return sum(bi[i,j] for i,j in e5 if c[i]!=c[j])
bads = [sum(bi[e] for e in C(quad,2)) for quad in C(range(5),4)]
canon = [min(orbit(m)) if not any(m&q==q for q in bads) else -1 for m in range(1024)]
flags = sorted(set(canon)-{-1})
ix = {m:j for j,m in enumerate(flags)}
lu = np.array([ix.get(m,-1) for m in canon],dtype=np.int16)
nf = len(flags)
K = np.zeros((nf,nf),dtype=object)
labels = [[424,6,128,130,138,384,388,20,134,150,182],
          [2,6,22,130,388,134,150],
          [2,18,148,424,6,22,58,128,130,138,156,384,388,134,146,150]]
for (b,sign),ms in zip([(0,1),(0,-1),(1,1)],labels):
    n = len(ms)
    Q = np.empty((n,n),dtype=object)
    for i in range(n):
        for j in range(i+1):
            Q[i,j] = Q[j,i] = next(zi)
    P = Q.copy()
    piv = []
    for i in range(n):
        piv.append(P[i,i])
        assert P[i,i]>0
        for j in range(i+1,n):
            for k in range(i+1,n):
                P[j,k] -= P[j,i]*P[i,k]/P[i,i]
    cols = []
    divisors = []
    turan = [tri_color((0,b)+ex) for ex in product(range(3),repeat=3)]
    for m in ms:
        o,s = orbit(m),orbit(rel(m,(1,0,2,3,4)))
        def value(w):
            return sum(w&u==u for u in o)+sign*sum(w&u==u for u in s)
        center = sum(map(value,turan))
        vals = [27*value(w)-center if w%2==b else 0 for w in flags]
        g = abs(reduce(gcd,vals))
        d = 1 << (max(abs(v)//g for v in vals)-1).bit_length()
        divisors.append(g*d)
        assert 64%d==0
        cols.append([(v//g)*(64//d) for v in vals])
    X = np.array(cols,dtype=object).T
    K += X @ np.array([[int(v*qden) for v in row] for row in Q],dtype=object) @ X.T
    print("type/parity",b,sign,"full feature denominators",divisors,
          "all LDL pivots >",F(int(min(piv)*10**7)-1,10**7),flush=True)
assert next(zi,None) is None

E = list(C(range(8),2))
bit = {e:1<<j for j,e in enumerate(E)}
def edge(i,j):
    return bit[tuple(sorted((i,j)))]
A = []
for G in nx.graph_atlas_g():
    if len(G)!=7 or any(len(c)>3 for c in nx.find_cliques(G)): continue
    base = sum(edge(i,j) for i,j in G.edges())
    tris = [sum(1<<i for i in c) for c in C(range(7),3) if all(G.has_edge(*e) for e in C(c,2))]
    for m in range(128):
        if not any(m&s==s for s in tris):
            A.append(base+sum(edge(i,7) for i in range(7) if m>>i&1))
A = np.array(A,np.uint32)
print("8-vertex extensions checked (duplicates allowed)",len(A),flush=True)

# Coefficient of 4-tr f is 4 minus a linear combination of non-induced
# cycle probabilities among distinct slots. In the actual graph the eight
# slot values are drawn independently WITH replacement.
rhs = np.full(len(A),44800,dtype=np.int64)
for k in range(2,9):
    ms = []
    for c in C(range(8),k):
        if k==2: ms.append(edge(*c)); continue
        for p in permutations(c[1:]):
            if p[0]>p[-1]: continue
            h = (c[0],)+p
            ms.append(sum(edge(h[j-1],h[j]) for j in range(k)))
    coef = F(11200*fc[k]*3**k,45*len(ms))
    assert coef.denominator==1
    ms = np.array(ms,np.uint32)
    for j in range(0,len(A),160):
        rhs[j:j+160] -= int(coef)*((A[j:j+160,None]&ms)==ms).sum(axis=1)

# Uniform choice of an unordered root pair and an unordered split of its
# complement into two triples: 28*10=280 choices. Each Gram product is
# invariant under both reversing the roots and exchanging the two triples.
total = np.zeros(len(A),dtype=object)
for i,j in E:
    rem = sorted(set(range(8))-{i,j})
    def induced(t):
        p = (i,j)+tuple(t)
        m = np.zeros(len(A),dtype=np.int16)
        for u,w in e5:
            m += ((A&edge(p[u],p[w]))!=0).astype(np.int16)*bi[u,w]
        h = lu[m]
        assert h.min()>=0
        return h
    for s in C(rem[1:],2):
        t = (rem[0],)+s
        total += K[induced(t),induced(sorted(set(rem)-set(t)))]

D = 280*64**2*qden
rr = rhs.astype(object)*D-11200*total
assert min(rr)>=0
# A graph is complete multipartite iff it has no induced triple with one edge.
multipartite = np.ones(len(A),dtype=bool)
one_edge_triples = np.zeros(len(A),dtype=np.int16)
for t in C(range(8),3):
    v = sum(((A&bit[e])!=0).astype(np.int16) for e in C(t,2))==1
    multipartite &= ~v
    one_edge_triples += v
assert np.array_equal(rr==0,multipartite)
gap = F(int(min(rr[~multipartite])),11200*D)
assert gap==F(4212917,9052160000)
# Obtain the strongest direct bound from these rows in terms of the
# probability that three iid slots induce exactly one edge.
stability = min(F(56*int(r),11200*D*int(j)) for r,j in zip(rr,one_edge_triples) if j)
print("VERIFIED: zero residual iff complete multipartite; least strict residual",gap)
print("4 - 9*s+/n^2 >= c * Pr[three iid vertices span exactly one edge], c =",stability)
```
