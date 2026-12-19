```python
from collections import defaultdict

p = 79
I = sorted({a*a % p for a in range(p)})

# Exact elements of Z[zeta]: fold modulo X^p-1, then subtract the
# X^(p-1) coefficient times Phi_p to obtain a unique representative.
def elt(terms):
    v = [0]*p
    for e, n in terms:
        v[e % p] += n
    return tuple(n-v[-1] for n in v)

def const(n):
    return elt([(0, n)])

def add(f, g, sign=1):
    return tuple(x+sign*y for x, y in zip(f, g))

def mul_sparse(f, terms):
    return elt((i+e, x*n) for e, n in terms for i, x in enumerate(f) if x)

def degree(f):
    return len({elt((a*i, n) for i, n in enumerate(f) if n)
                for a in range(1, p)})

def audit(F, a, b, k):
    # d=(Re(zeta^b-zeta^a), Im(zeta^b-zeta^a), k);
    # v=d cross e_z; u=v+pi*(d cross v).
    # Key = (2i <P,v>, 2 <P,d cross v>), exact by transcendence of pi.
    levels = defaultdict(list)
    for i, fiber in F.items():
        A = elt([(b-i,1), (i-b,-1), (a-i,-1), (i-a,1)])
        B0 = mul_sparse(k, [(b-i,1), (i-b,1), (a-i,-1), (i-a,-1)])
        for slot, t in enumerate(fiber):
            B = add(B0, mul_sparse(t, [(b-a,2), (a-b,2), (0,-4)]))
            levels[A,B].append((i,slot))
    return len(levels), sorted(v for v in levels.values() if len(v)>1)

# Unequal, non-arithmetic fibers in a maximal proper subfield of K_79.
H = sorted({pow(a, 13, p) for a in range(1, p)})
eta = elt((a, 1) for a in H)
assert len(H) == 6 and degree(eta) == 13
F = {i: [const(t) for t in range(2*(i % 4)+1)] +
        [add(const(20+i % 3), eta)] for i in I}
# |eta| <= 6, so the final slot is strictly above all integer slots.
N = sum(map(len, F.values()))
m, groups = audit(F, 0, 1, F[1][-1])
assert m == N-1 and groups == [[(0,0), (1,len(F[1])-1)]]
print("proper subfield: H =", H, "degree =", degree(eta),
      "N =", N, "m =", m, "collisions (index,slot) =", groups)

# At the threshold: force the same nonzero slope on two distinct chords.
i, j = next((i,j) for i in I for j in I if 1 < i < j and (i+j) % p == 1)
L = elt((e,1) for e in range(i,j))   # (zeta^j-zeta^i)/(zeta-1)
assert mul_sparse(L, [(1,1),(0,-1)]) == elt([(j,1),(i,-1)])
assert degree(L) == 39
G = {s: [const(0)] for s in I}
G[1], G[j] = [const(1)], [L]
m1, groups1 = audit(G, 0, 1, const(1))
m2, groups2 = audit(G, 1, j, add(L, const(1), -1))
assert groups1 == [[(0,0),(1,0)], [(i,0),(j,0)]]
assert groups2 == [[(1,0),(j,0)]]
print("threshold: chords =", ((0,1),(i,j)), "ratio degree =", degree(L),
      "N =", len(G), "matched-direction m =", m1,
      "other-direction m =", m2, "other collision =", groups2)
```
