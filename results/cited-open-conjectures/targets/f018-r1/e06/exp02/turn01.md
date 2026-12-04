```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def row(N, d, H):
    # Collect the j sum first. The remaining free-mark polynomial is
    # (1+z)^b * sum_t C(G,t) C(T-t,J-t) z^t.
    out = [0] * (H + 1)
    for u in range(min(2*N, d, H) + 1):
        J = H-u
        for v in range(min(4*N, d-u) + 1):
            T = 9*N-u-v
            if J > T:
                continue
            weight = C(2*N, u) * C(2*N-u, d-u-v) * sum(
                C(2*N, j)*C(2*N, v-j)*C(4*N-d+j, 2*N)
                for j in range(max(0, v-2*N), min(2*N, v)+1))
            if not weight:
                continue
            for b in range(u+1):
                G = 6*N-v-b
                w = weight*C(2*N,b)*C(3*N,u-b)
                for t in range(min(G, J)+1):
                    s = w*C(G,t)*C(T-t,J-t)
                    for l in range(b+1):
                        out[t+l] += s*C(b,l)
    return [s*C(2*N,N) for s in out]

# Independent calculation: Ptolemy recursion and sparse Laurent multiplication.
# Use an additive exponent encoding; radix 1024 exceeds the full exponent
# spread of the products used in this independent check (N <= 3).
seed = [(0,3),(3,6),(0,6),(0,2),(3,5),(6,8)]
unit = [1024**i for i in range(6)]
def mul(f, g):
    out = defaultdict(int)
    for i, a in f.items():
        for j, b in g.items():
            out[i+j] += a*b
    return dict(out)

@cache
def arc(i, j):
    if i > j:
        return arc(j, i)
    if j-i in (1, 8):
        return {0: 1}
    if (i,j) in seed:
        return {unit[seed.index((i,j))]: 1}
    for s, (a,b) in enumerate(seed):
        if i < a < j < b or a < i < b < j:
            out = defaultdict(int)
            for x,y in ((a,b),(b,a)):
                for e,c in mul(arc(i,x),arc(j,y)).items():
                    out[e-unit[s]] += c
            return dict(out)
    raise ValueError((i,j))

def center(N, d, H, q):
    return (d-9*N+q, 4*N-H-d, H-4*N, 3*N-H, 3*N, d-4*N)

def half(arcs, N):
    f = {0:1}
    for i,j in arcs:
        for _ in range(2*N):
            f = mul(f,arc(i,j))
    return f

for N in (1,2,3):
    left = half([(1,5),(2,4),(2,5)],N)
    right = half([(5,7),(1,7),(1,8)],N)
    if len(left) > len(right):
        left,right = right,left
    checked = 0
    for d in range(6*N+1):
        for H in range(2,9*N+1):
            a = row(N,d,H)
            base = sum(e*w for e,w in zip(center(N,d,H,0),unit))
            for q in range(-1,H+2):
                direct = sum(c*right.get(base+q-i,0) for i,c in left.items())
                expected = a[q] if 0 <= q <= H else 0
                assert direct == expected, (N,d,H,q,direct,expected)
                checked += 1
    print("Ptolemy matches:", N, checked, "coefficients", flush=True)

tested = triples = failures = newton_failures = 0
best = None
for N in (1,2,3,4,8,16,32,128):
    local = None
    dmax,Hmax = (6*N,9*N) if N<=4 else (8,14)
    for d in range(dmax+1):
        for H in range(2,Hmax+1):
            a = row(N,d,H)
            tested += 1
            for q in range(1,H):
                L,M,R = a[q-1:q+2]
                if not L*R:
                    continue
                triples += 1
                failures += M*M < L*R
                newton_failures += M*M*q*(H-q) < L*R*(q+1)*(H-q+1)
                if local is None or M*M*local[1] < L*R*local[0]:
                    local = (M*M,L*R,d,H,q)
                    if best is None or M*M*best[1] < L*R*best[0]:
                        best = (M*M,L*R,N,d,H,q,L,M,R)
    print("N, minimizing (d,H,q), exact floor(10^6 M^2/LR):",
          N, local[2:], 10**6*local[0]//local[1], flush=True)

print("rows, positive-endpoint triples, failures, Newton-bound failures:",
      tested, triples, failures, newton_failures)
_,_,N,d,H,q,L,M,R = best
print("minimum:", (N,d,H,q), center(N,d,H,q), (L,M,R), Fraction(M*M,L*R))
print("sample N=2,d=3,H=5:", center(2,3,5,2), row(2,3,5))
```
