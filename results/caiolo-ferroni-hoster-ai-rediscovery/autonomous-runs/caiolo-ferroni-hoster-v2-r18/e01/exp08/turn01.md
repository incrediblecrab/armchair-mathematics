```python
from collections import Counter
from itertools import product
from math import prod

# f[T][s] counts component-rank arrays, not flat flags yet.
# The two bits of s_i record whether row i visits ranks 1 and 2.
f = [Counter() for _ in range(32)]
states = [v for v in product(range(4), repeat=3) if 1 <= sum(v) <= 5]
def visit(v, T, s):
    f[T][s] += 1
    for w in states:
        if sum(w) > sum(v) and all(a <= b for a, b in zip(v, w)):
            u = tuple(a | (1 if b == 1 else 2 if b == 2 else 0)
                      for a, b in zip(s, w))
            visit(w, T | (1 << (sum(w)-1)), u)
visit((0,0,0), 0, (0,0,0))

# Boolean inclusion-exclusion, then the stable complements of Theorem 4.9.
h = [v.copy() for v in f]
for i in range(5):
    for T in range(32):
        if T & (1 << i):
            h[T].subtract(h[T ^ (1 << i)])
G = [Counter() for _ in range(3)]
for S in range(16):
    if not (S & (S << 1)):
        G[S.bit_count()].update(h[31 ^ S])

def weights(p, q):
    c = p*(p-1)*q*q//2
    return (1, p*q, p+c, p*q+2*c)

def gamma(branches):
    W = [weights(*v) for v in branches]
    return tuple(sum(n*prod(w[i] for w,i in zip(W,s)) for s,n in g.items())
                 for g in G)

def delta(v):
    a,b,c = v
    return b*b-4*a*c

for P in [((2,3),(3,5),(7,4)), ((2,101),(17,3),(5,23)),
          ((2,3),(2,3),(2,3))]:
    v = gamma(P)
    print("branches, gamma, discriminant:", P, v, delta(v))

# Test the whole orthant p_i=2+u_i, q_i=3+v_i, by exact expansion.
# W[i,j][s] = coefficient of u^i v^j in twice component weight s.
p1, q1, pp, qq = (2,1,0), (3,1,0), (2,3,1), (9,6,1)
W = {}
for i,j in product(range(3), repeat=2):
    a, d = 2*p1[i]*q1[j], pp[i]*qq[j]
    W[i,j] = (2*int(i==j==0), a, 2*p1[i]*int(j==0)+d, a+2*d)

# Base 5 packs six exponents without carry even after one squaring.
C = {}
for e in product(range(3), repeat=6):
    rows = [W[e[k],e[k+1]] for k in (0,2,4)]
    v = tuple(sum(n*prod(w[i] for w,i in zip(rows,s))
                  for s,n in g.items() if n) for g in G)
    if any(v):
        C[sum(x*5**j for j,x in enumerate(e))] = v

def eval_packed(k, x):
    return prod(t**((k//5**j)%5) for j,t in enumerate(x))
for P in [((2,3),(3,5),(7,4)), ((4,8),(3,7),(9,5))]:
    x = tuple(n-b for pair in P for n,b in zip(pair,(2,3)))
    assert tuple(sum(v[i]*eval_packed(k,x) for k,v in C.items()) for i in range(3)) == tuple(8*a for a in gamma(P))

print("8*gamma support union:", len(C), "constant:", C[0])
# A common negative evaluation, if available, is a smaller certificate.
separators = [k for k in range(1,101)
              if all(k*b-k*k*a-c >= 0 for a,b,c in C.values())
              and k*C[0][1]-k*k*C[0][0]-C[0][2] > 0]
print("integer k certifying gamma(-1/k)<0 coefficientwise:", separators)
if separators:
    k = separators[len(separators)//2]
    coeff = [k*b-k*k*a-c for a,b,c in C.values()]
    print("separator k, constant, positive count, least positive, largest:",
          k, k*C[0][1]-k*k*C[0][0]-C[0][2],
          sum(z>0 for z in coeff), min(z for z in coeff if z>0), max(coeff))

D = Counter()
for i,(a,b,c) in C.items():
    for j,(aa,bb,cc) in C.items():
        D[i+j] += b*bb-4*a*cc
print("64*discriminant: constant, #negative, #positive, min nonzero, max:",
      D[0], sum(n<0 for n in D.values()), sum(n>0 for n in D.values()),
      min(n for n in D.values() if n), max(D.values()))
```
