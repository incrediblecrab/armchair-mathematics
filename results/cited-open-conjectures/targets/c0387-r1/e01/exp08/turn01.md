```python
from itertools import permutations, product
from math import comb
import numpy as np

def hex_counts(k, N):
    # Index the opposite even and odd vertices alike: the hexagon is K_3,3
    # minus the diagonal. Transposition exchanges the two cuts.
    reps = sorted({tuple(sorted((a, b, k-a-b)))
                   for a in range(k+1) for b in range(k-a+1)})
    orbits = [sorted(set(permutations(a))) for a in reps]
    sizes = [len(o) for o in orbits]
    starts = np.cumsum([0] + sizes[:-1])
    c0, c1, c2 = (k - np.array([b for o in orbits for b in o])).T
    B = []
    for a in reps:
        r0, r1, r2 = (k-x for x in a)
        # Fix x_01. Nonnegativity of the other five edges gives this interval.
        lo = np.maximum(0, np.maximum(c1-r2, c0+c1-r1-r2))
        hi = np.minimum(r0, np.minimum(c1, c0+c1-r2))
        B.append(np.add.reduceat(np.maximum(0, hi-lo+1), starts))
    B = np.array(B, dtype=object)
    v = np.ones(len(reps), dtype=object)
    ans = {}
    for n in range(1, N+1):
        v = B @ v
        ans[n] = sum(m*x for m, x in zip(sizes, v))
    return ans

def four_counts(k, N):
    # Left cut (a,b,0,c); right cut (w,0,v,u), stored reflected as (u,v,w).
    # Closure preserves p=a-b-c=u-v-w. The resulting block T is symmetric.
    blocks = {}
    for a, b, c in product(range(k+1), repeat=3):
        blocks.setdefault(a-b-c, []).append((a,b,c))
    ans = [0]*(N+1)
    for p, states in blocks.items():
        a, b, c = np.array(states).T
        T = ((a[:,None]+c <= k) & (c[:,None]+a <= k) &
             (c[:,None]+c+p >= 0)).astype(np.int64)
        assert np.array_equal(T, T.T)
        degree = int(T.sum(axis=1).max())
        Z = T
        for n in range(2, N+1):
            if Z.dtype != object and int(Z.max())*degree > (1<<63)-1:
                Z, T = Z.astype(object), T.astype(object)
            Z = Z @ T
            if k <= (4*n-1)//2+1:
                # tr(T^(2n)) = ||T^n||_F^2; square and sum as Python ints.
                ans[n] += sum(x*x for x in map(int, Z.flat))
    return {n:ans[n] for n in range(2,N+1) if k <= (4*n-1)//2+1}

def analyze(name, data, dim):
    negative, zeros, higher = [], [], 0
    for n, L in data.items():
        d = dim(n)
        s = d-2
        q = s//2
        assert len(L) == q+2
        h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
             for i in range(q+2)]
        g = []
        for i in range(q+1):
            g.append(h[i]-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
        # The next independently counted margin was not used to obtain gamma.
        assert h[q+1] == sum(x*comb(s-2*j,q+1-j) for j,x in enumerate(g))
        if name == "hex":
            assert g[1] == 3**(n+1)-6*n-3
        if name == "four" and n == 2:
            assert (L[1],g[1]) == (41,24)
        higher += max(0,len(g)-2)
        zeros.extend((n,i) for i,x in enumerate(g) if x == 0)
        negative.extend((n,i,x) for i,x in enumerate(g) if x < 0)
        if n in (2,3) or min(g)<0:
            print(name,n,"L =",L,"gamma =",g,flush=True)
        elif n in (7,15,max(data)):
            print(name,n,"gamma_2 =",g[2],"gamma_top =",g[-1],flush=True)
    print(name,"range",(min(data),max(data)),"higher coefficients tested",higher,
          "zeros",zeros,"negative",negative,flush=True)

H, F = 30, 7
hexdata = {n:[] for n in range(1,H+1)}
for k in range(3*H//2+2):
    for n,x in hex_counts(k,H).items():
        if k <= 3*n//2+1:
            hexdata[n].append(x)
analyze("hex", hexdata, lambda n:3*n+2)

fourdata = {n:[] for n in range(2,F+1)}
for k in range((4*F-1)//2+2):
    for n,x in four_counts(k,F).items():
        fourdata[n].append(x)
analyze("four", fourdata, lambda n:4*n+1)
```
