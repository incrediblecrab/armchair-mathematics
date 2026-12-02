```python
from fractions import Fraction
from itertools import combinations
from math import isqrt
from collections import Counter
import numpy as np
import time

# Seek integer weights w and a witness chord (i,j) at EACH vertex i such that
# w_i/L_k > (w_v+w_z)/L_r for every other chord in that class.
# For arbitrary positive heights, take i maximizing h_i/w_i. Its witness
# then has a strictly largest sum-slope, attained by exactly one secant
# when the base chords are oriented consistently.
def certificate(p, W):
    A = np.array(sorted({x*x % p for x in range(p)}))
    present = np.zeros(p, bool)
    present[A] = True
    K = min(p//2, max(16, 4*W)) if p != 47 else p//2
    k = np.arange(1, K+1, dtype=np.int64)
    rows = np.arange(p)
    I = ((rows[:,None]-k)*((p+1)//2)) % p
    J = (I+k) % p
    use = present[I] & present[J]
    ii, jj = I[use], J[use]
    D, t = 10**5, 3*p*p
    den = k*(t-5*k*k)
    # L_k/(2*pi/p) <= k; L_r/(2*pi/p) >= den[r]/t.
    # For omitted r>K use monotonicity of the actual lengths, not of den.
    ceil = lambda a,b: (a+b-1)//b
    tail = (ceil(2*W*t*D, (K+1)*(t-5*(K+1)**2)) if K < p//2 else 0)
    assert 2*W*t*D + p*t < 2**63
    w = present.astype(np.int64)
    for step in range(1, 101):
        upper = np.where(use, ceil((w[I]+w[J])*(D*t), den), 0)
        win = upper.argmax(axis=1)
        best = np.maximum(upper[rows,win], tail)
        upper[rows,win] = 0
        second = np.maximum(upper.max(axis=1), tail)
        other = np.broadcast_to(best[:,None], I.shape).copy()
        other[rows,win] = second
        needed = (1 + k*other//D)[use]
        new = np.full(p, W+1, np.int64)
        np.minimum.at(new, ii, needed)
        np.minimum.at(new, jj, needed)
        new[~present] = 0
        if new.max() > W:
            return None
        if np.array_equal(new, w):
            return {int(i):int(w[i]) for i in A}, step
        assert np.all(new >= w)
        w = new
    return None

def exact_witness_table(p, w):
    C = [[] for _ in range(p)]
    for i,j in combinations(sorted(w), 2):
        C[(i+j)%p].append((i,j,min(j-i,p-j+i)))
    t = 3*p*p
    options = {i:[] for i in w}
    for c in C:
        for i,j,k in c:
            comp = max(Fraction((w[v]+w[z])*t*k, r*(t-5*r*r))
                       for v,z,r in c if (v,z)!=(i,j))
            for a,b in [(i,j),(j,i)]:
                if comp < w[a]:
                    options[a].append((comp/w[a],b))
    chosen = {i:min(options[i]) for i in sorted(w)}
    print("p=47 exact certificate (i, weight, witness neighbor):",
          [(i,w[i],b) for i,(_,b) in chosen.items()])
    print("largest certified competitor / anchor slope ratio:",
          max(x for x,_ in chosen.values()))

start = time.monotonic()
hist, missed, tested = Counter(), [], []
for p in range(47, 5000, 16):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    tested.append(p)
    for W in (4,8,16,32,64,128):
        result = certificate(p,W)
        if result is not None:
            weights, steps = result
            hist[W] += 1
            if p == 47:
                exact_witness_table(p, weights)
            break
    else:
        missed.append(p)
    if time.monotonic() - start > 205:
        break
print("tested", len(tested), "primes 47 <= p <=", tested[-1], "with p = 15 mod 16")
print("weight caps at first certificate:", dict(hist), "uncertified:", missed)
```
