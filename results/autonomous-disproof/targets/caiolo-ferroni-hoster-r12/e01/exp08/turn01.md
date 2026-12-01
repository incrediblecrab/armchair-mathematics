```python
from sympy import ZZ, primerange
from sympy.polys.rings import ring

R, q, m, n = ring("q,m,n", ZZ)
one, zero = R.one, R.zero
rank = (0, 1, 1, 2, 2, 2, 3)
above = (
    (1, m, n, 1, 1, m*n, 1),
    (0, 1, 0, 1, 0, n, 1),
    (0, 0, 1, 0, 1, m, 1),
    (0, 0, 0, 1, 0, 0, 1),
    (0, 0, 0, 0, 1, 0, 1),
    (0, 0, 0, 0, 0, 1, 1),
    (0, 0, 0, 0, 0, 0, 1),
)
G = {(0, 0): one}
for h in range(1, 4):
    for k in range(h+1):
        G[h, k] = G.get((h-1, k), zero) + q**(h-k)*G.get((h-1, k-1), zero)

# Solve the top column of A H* = Z, using Propositions 4.6 and 4.7:
# A_st = (-1)^d (1+x+...+x^d), Z_st = (-x)^d.
H = {}
for a in reversed(range(4)):
    for s in reversed(range(7)):
        corank = 6-a-rank[s]
        h = [zero]*corank + [(-1)**corank * one]
        for b in range(a, 4):
            for t, count in enumerate(above[s]):
                if not count or (a, s) == (b, t):
                    continue
                dr = rank[t]-rank[s]
                d = b-a+dr
                weight = -(-1)**d * count * G[3-a, b-a] * q**((3-b)*dr)
                for j, c in enumerate(H[b, t]):
                    term = weight*c
                    for k in range(d+1):
                        h[j+k] += term
        H[a, s] = h

h = H[0, 0]
assert h[6] == 0 and h[:6] == h[:6][::-1]
g0 = h[0]
g1 = h[1]-5*g0
g2 = h[2]-10*g0-3*g1
D = g1**2-4*g0*g2
gam = (g0, g1, g2)
assert all(all(i <= 1 and j <= 1 for k,i,j in g) for g in gam)

def at(p, Q, M, N):
    return sum(int(c)*Q**k*M**i*N**j for (k,i,j),c in p.items())

for Q,M,N in ((2,2,2), (3,2,3), (5,5,5)):
    print("q,m,n", (Q,M,N), "gamma", tuple(at(g,Q,M,N) for g in gam),
          "D", at(D,Q,M,N))

# Exact integer minimization in n for every m and prime q <= 251.
tested = 0
best = None
at22 = 0
for Q in primerange(2, 252):
    coef = [[0]*3 for _ in range(3)]
    for (k,i,j),c in D.items():
        coef[i][j] += int(c)*Q**k
    best_q = None
    for M in range(2, Q+1):
        C,B,A = (sum(coef[i][j]*M**i for i in range(3)) for j in range(3))
        candidates = {2, Q}
        if A > 0:
            floor_vertex = (-B)//(2*A)
            candidates.update(v for v in (floor_vertex, floor_vertex+1) if 2 <= v <= Q)
        v,N = min((A*N*N+B*N+C,N) for N in candidates)
        item = (v,Q,M,N)
        best_q = item if best_q is None else min(best_q,item)
        tested += Q-1
    best = best_q if best is None else min(best,best_q)
    at22 += best_q[2:] == (2,2)
print("ordered triples covered", tested, "global minimum (D,q,m,n)", best,
      "number of primes with minimum at (2,2)", at22)
if best[0] < 0:
    _,Q,M,N = best
    print("counterexample H* ascending", [at(p,Q,M,N) for p in h[:6]])

# Stronger test: polynomial coefficient certificates on the infinite domain.
# In the ordered substitution, symmetry lets us take q >= m >= n >= 2.
assert all(D.get((k,j,i),0) == c for (k,i,j),c in D.items())
v = min(k for k,i,j in D)
print("common q power in D", v)
for label, Q, M, N in (
    ("independent shifts", 2+q, 2+m, 2+n),
    ("ordered gaps", 2+n+m+q, 2+n+m, 2+n),
):
    shifted = sum((c * Q**(k-v) * M**i * N**j
                   for (k,i,j),c in D.items()), zero)
    neg = sum(c < 0 for c in shifted.values())
    print(label, "terms", len(shifted), "negative", neg,
          "constant", shifted.get((0,0,0),0), "least coefficient", min(shifted.values()))
    if not neg:
        break
```
