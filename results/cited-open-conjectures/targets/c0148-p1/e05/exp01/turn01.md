```python
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, prod
from collections import Counter

# Independent numerical evaluation by (13) of Haglund-Wilson, on the
# transpose diagram. Keep the last row as the transfer-matrix state.
def J(mu, X, q, t):
    states = {(): F(1)}
    for y in range(mu[0]):
        w = sum(h > y for h in mu)
        nxt = {}
        for u in permutations(range(len(X)), w):
            within = sum(u[j] > u[k] for j in range(w) for k in range(j+1, w))
            local = prod(X[c] for c in u) * t**(comb(w, 2) - within)
            if y == 0:
                nxt[u] = local * (1-t)**w
                continue
            total = F(0)
            for v, prev in states.items():
                if any(u[j] in v[:j] for j in range(w)):
                    continue
                cross = sum(u[j] > v[k] for j in range(w) for k in range(j))
                weight = t**(-cross)
                for j in range(w):
                    L, A = mu[j]-y, w-1-j  # leg+1, arm
                    if u[j] == v[j]:
                        weight *= 1-q**L*t**(A+1)
                    else:
                        weight *= 1-t
                        if u[j] > v[j]:
                            weight *= q**L*t**A
                total += prev * weight
            nxt[u] = local * total
        states = nxt
    return sum(states.values(), F(0))

def principal(mu, m, q, t):
    return prod(t**i - q**j*t**m
                for i, row in enumerate(mu) for j in range(row))

seeds = [((8,7,1),4,2), ((5,4,4,1),5,1)]
q = F(2)
for mu, m, d in seeds:
    X = tuple(map(F, range(1, m+1)))
    for t in (F(1,3), q**(-d)):
        ps = J(mu, tuple(t**i for i in range(m)), q, t)
        assert ps == principal(mu, m, q, t)
    second = J(mu, X, q, q**(-d))
    i = next(i for i, h in enumerate(mu) if h > d*(m-i))
    control = tuple(h-(j == i) for j,h in enumerate(mu))
    inside = J(control, X, q, q**(-d))
    assert inside != 0
    print("seed", mu, "m,d", (m,d), "principal", ps, "second", second,
          "one-cell-inside control", control, inside, flush=True)

# Exact support certificate for the full screen. At GENERIC (q,t), make
# the power-sum substitution p_r(U)=p_r(A)-(1-q^r)/(1-t^r)*p_r(B).
# The reproducing kernel of (2.1) factors as
#   Pi(Z,U) = Pi(Z,A) * product_{z in Z,b in B}(1-z*b).
# Its P-expansion therefore starts with partitions of length <= len(A)
# and adds at most len(B) vertical strips by elementary Macdonald Pieri.
# If mu is unreachable, J_mu[U]=0 before parameter specialization.
@cache
def least_predecessor(mu, b):
    # Removing a vertical strip decreases each row by at most one;
    # reducing all nonempty rows at once attains the componentwise minimum.
    if not b or not mu:
        return mu
    return least_predecessor(tuple(h-1 for h in mu if h > 1), b-1)

@cache
def check_alphabet(d):
    # At t=2^(-d), each block B=(2^-1*x,...,2^-d*x) contributes
    # precisely x to U. Check every power sum used in degrees <= 30.
    t = q**(-d)
    for r in range(1,31):
        assert -(1-q**r)/(1-t**r) * sum(q**(-s*r) for s in range(1,d+1)) == 1
    return True

def parts(n, cap, rows):
    if n == 0:
        yield ()
    elif rows:
        for h in range(min(n, cap), 0, -1):
            for rest in parts(n-h, h, rows-1):
                yield (h,)+rest

counts, by_d = Counter(), Counter()
short_interior = 0
for n in range(12,31):
    for mu in parts(n, n, 7):
        for m in range(max(3,len(mu)),8):
            for a,h in enumerate(mu):  # violating row is a+1
                d, rem = divmod(h-1, m-a)
                if rem or not d:
                    continue
                if any(v > d*(m-j) for j,v in enumerate(mu) if j != a):
                    continue
                b = d*(m-a)
                assert check_alphabet(d)
                pred = least_predecessor(mu, b)
                assert len(pred) > a
                counts[m] += 1
                by_d[d] += 1
                short_interior += (0 < a < len(mu)-1 and len(mu) < m)
                if (mu,m,d) in seeds:
                    print("seed certificate: (mu,a,b,least predecessor)", (mu,a,b,pred))

print("certified identically zero by m:", sorted(counts.items()))
print("by d:", sorted(by_d.items()))
print("total:", sum(counts.values()), "short with strictly interior violating row:", short_interior)
```
