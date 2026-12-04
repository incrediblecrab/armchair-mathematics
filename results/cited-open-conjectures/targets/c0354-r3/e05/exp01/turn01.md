```python
from math import comb
from itertools import combinations
from collections import Counter
import numpy as np

H = 9
words = np.arange(512)
U = np.array([[(int(w) & ((1 << h) - 1)).bit_count() for h in range(10)]
              for w in words], dtype=np.int16)
K = np.maximum.reduce([U[:, h, None] + U[None, :, h] - h for h in range(10)])
pop = U[:, 9]

def compatible(x, y):
    a, w, b = x
    e, v, f = y
    return K[w, v] >= max(a + e, int(pop[w] + pop[v]) + b + f - H)

profiles = [(a, w, b) for a in range(10) for b in range(10) for w in range(512)
            if compatible((a,w,b), (a,w,b))]
assert all(a+b <= 4 for a,w,b in profiles)
interior = [x for x in profiles if x[0]+x[2] < 4]
def boundary(i, long):
    return (i, (1 << (2*i+long))-1, 4-i)
B = [boundary(i,t) for i in range(5) for t in (0,1)]
assert set(profiles)-set(interior) == set(B)
edges = [(j,k) for j,k in combinations(range(10), 2) if compatible(B[j], B[k])]
assert edges == [(j,j+1) for j in range(9)]

# Independently verify the full common neighborhood of each boundary edge,
# not just compatibility of the two boundary words.
for j,k in edges:
    i = k//2
    left_end, right_start = 2*i, 2*i + (1 if j%2 == 0 else -1)
    right_cap = 4-i + (j%2)
    for x in profiles:
        a,w,b = x
        blocks = (U[w,left_end] >= a+i and
                  pop[w]-U[w,right_start]+b <= right_cap)
        assert bool(blocks) == bool(compatible(x,B[j]) and compatible(x,B[k]))

def S(d,k):
    return sum(comb(d,j) for j in range(k+1))
def col(fn):
    return np.array([fn(t) for t in range(1,700)], dtype=np.int64)
def outer(x,y):
    return x[:,None]*y[None,:]

# Integer identities for the two overlap comparisons, including equality cases.
for a in range(1,5):
    c = 5-a
    m, d = col(lambda t:t+2*a)[:,None], col(lambda t:t+2*c)[None,:]
    A, C = col(lambda t:S(t+2*a,a))[:,None], col(lambda t:S(t+2*c,c))[None,:]
    L, R = col(lambda t:S(t+2*a-1,a-1))[:,None], col(lambda t:S(t+2*c-1,c-1))[None,:]
    x, y = col(lambda t:comb(t+2*a-1,a))[:,None], col(lambda t:comb(t+2*c-1,c))[None,:]
    O = L*(C-R) + (A-L)*R
    DL = 2*A*col(lambda t:S(t+2*c-2,c-1))[None,:]
    DR = 2*C*col(lambda t:S(t+2*a-2,a-1))[:,None]
    assert np.array_equal((O-DL)*(d-1), y*((d-1)*L-c*A))
    assert np.array_equal((O-DR)*(m-1), x*((m-1)*R-a*C))
    assert np.all(m*L <= a*A) and np.all(d*R <= c*C)
    assert np.all(O <= np.maximum(DL,DR))
print("ordered boundary vertices: S0,L0,S1,L1,S2,L2,S3,L3,S4,L4")
print("distinct compatible boundary edges:", edges, "overlap comparison identities passed")

N = Counter((a,b) for a,w,b in interior)
mult = [512,260,92,20]
assert all(N[a,b] == mult[a+b] for a in range(4) for b in range(4-a))
print("interior multiplicities, total profiles:", mult, len(interior))
def W(z):
    return sum(v*comb(z,j) for j,v in enumerate(mult))
def differences(f,degree):
    row = [f(700+j) for j in range(degree+1)]
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    assert min(out) > 0
    return out
print("Newton coefficients at M=700 of 27M^3-W(2M):",
      differences(lambda M:27*M**3-W(2*M),3))
print("Newton coefficients at M=700 of C(M+8,4)-27M^3:",
      differences(lambda M:comb(M+8,4)-27*M**3,4))

Cbin = [col(lambda t:comb(t,i)) for i in range(5)]
T = [col(lambda t:S(t+2*i,i)) for i in range(5)]
P = np.maximum.reduce([2*outer(T[i],T[4-i]) for i in range(5)])
weights = {(a,b):outer(Cbin[a],Cbin[b]) for a in range(5) for b in range(5-a)}
BW = np.maximum.reduce([weights[i,4-i] for i in range(5)])
assert np.all(2*BW <= P)
UW = sum(n*weights[key] for key,n in N.items())
tri = np.triu(np.ones(P.shape,dtype=bool))
survive = tri & (UW+BW > P)
print("finite pairs / survivors / largest surviving q:",
      int(tri.sum()), int(survive.sum()), int(np.nonzero(survive)[1].max()+1))

# Separate zero- and one-boundary cases; use only compatible interior vertices.
cases = [survive & (UW>P)]
for y in B:
    a,_,b = y
    counts = Counter((e,f) for e,v,f in interior if compatible((e,v,f),y))
    upper = weights[a,b] + sum(n*weights[key] for key,n in counts.items())
    cases.append(survive & (weights[a,b]>0) & (upper>P))
live = np.logical_or.reduce(cases)
print("cases surviving neighborhood-sum bound [none,S0,L0,...,S4,L4]:",
      [int(x.sum()) for x in cases])
print("distinct pairs still live:", int(live.sum()),
      "first 20:", [(int(p+1),int(q+1)) for p,q in zip(*np.nonzero(live))][:20])
```
