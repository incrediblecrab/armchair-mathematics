```python
from collections import Counter
import sympy as s

u = s.symbols("u")
U = s.Poly(u, u, domain=s.ZZ)
one = U**0

# P(u)=u*L_p(u)-1. At a torsion zero x of order N, every conjugate
# satisfies |x+1/x| >= 1/2. There is a unit a mod N within 2 of N/4:
# for odd N take the nearest integer; for N=2h with h odd take the odd
# one of (h+-1)/2; for N=4h take h+1 if h is even and h+2 otherwise.
# Thus N >= 51 is impossible since |2 cos(2*pi*a/N)| <= 8*pi/N < 1/2.
orders = {}
for N in range(1, 51):
    mod = s.cyclotomic_poly(N, u, polys=True)
    power = [(U**i).rem(mod) for i in range(N)]
    def val(i):
        return power[i % N]
    v, dv = val(1)+val(-1), val(1)-val(-1)
    for r in range(N):
        w, dw = val(r)+val(-r), val(r)-val(-r)
        if not (v*w-1).rem(mod).is_zero:
            continue
        A, B = (dv*w).rem(mod), (v*dw).rem(mod)
        if B.is_zero:
            c = "all" if A.is_zero else None
        else:
            c = -A.nth(B.degree())/B.LC()
            if not (A+c*B).is_zero:
                c = None
        orders.setdefault(N, []).append((r, c))
print("order in x: (residue of p, p giving a multiple root)", orders, flush=True)
assert set(orders) == {3, 6, 10, 24}
assert all(r % 2 == 0 for r, _ in orders[10])  # cannot occur for our primes
assert all(c != "all" and (c is None or c < 5 or c % N != r)
           for N, rows in orders.items() for r, c in rows)

# If the residual trace H is irreducible, t+2 square in Q[t]/H
# would imply H(u^2-2)=(-1)^d*f(u)*f(-u) for monic integral f.
# Since u^2-1 is also a signed norm, P must be C^eps times a signed
# norm, where C=u^4-4u^2+1 and eps=[p mod 24 in {5,19}].
spread = [sum(((v >> i) & 1) << (2*i) for i in range(8)).to_bytes(2, "little")
          for v in range(256)]
def sq(a):
    return int.from_bytes(b"".join(spread[b] for b in
                          a.to_bytes((a.bit_length()+7)//8, "little")), "little")
def quotient(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length()-b.bit_length()
        q ^= 1 << shift
        a ^= b << shift
    assert a == 0
    return q

limit = 10009
L = [0, 2]  # binary coefficient encodings of L_0 and L_1 mod 2
for i in range(2, (limit+1)//2+1):
    L.append((L[-1] << 1) ^ L[-2])

def direct_defect(p, eps):
    v, w = 2*one, U
    for _ in range(1, p):
        v, w = w, U*w-v
    F = (U*w-1).exquo((U**4-4*U**2+1)**eps)
    k = F.degree()//2
    g = s.Poly.from_dict({(i,): int(F.nth(2*i)) % 2 for i in range(k+1)}, u)
    norm = (-1)**k*g*g.compose(-U)
    delta = (F-norm).exquo_ground(2)
    return sum((int(c) % 2) << i for (i,), c in delta.terms())

summary = Counter()
for p in s.primerange(5, limit+1):
    m = (p-1)//2
    a, b = L[m+1], L[m]
    eps = int(p % 24 in (5, 19))
    # For monic even F of degree 2k, its signed-norm defect is
    # (F-(-1)^k*g(u)*g(-u))/2 mod 2, where g^2=F mod 2.
    # It is independent of the lift g. Defects multiply by the other
    # factor mod 2 in the product rule. P=L_(m+1)^2+L_m^2-5.
    defect_P = (sq(b) ^ b) if m % 2 == 0 else (sq(b) ^ a ^ 1)
    g = a ^ b ^ 1
    expected = (sq(quotient(g, 0b101)) << 2) if eps else 0
    obstruction = defect_P ^ expected
    if p < 150:
        direct = direct_defect(p, eps)
        assert obstruction == (direct ^ (direct << 4) if eps else direct)
    if m % 2:
        assert obstruction & 1
        witness = "constant"
    elif not eps:
        assert (obstruction >> (2*m)) & 1
        witness = "degree 2m"
    elif p != 5:
        assert (obstruction >> (2*m-2)) & 1
        witness = "degree 2m-2"
    else:
        assert obstruction == 0
        witness = "pure cyclotomic"
    summary[eps, witness] += 1
print("Exact signed-norm obstructions through", limit, dict(summary))

# t-2 and (t-2)(t+2) are negative at an interior residual trace root:
# P(2)=3; P(2*cos(pi/(2p)))=-1. For p>=7 the open arc between
# these angles has no torsion zero, by the order classification above.
# Only reducibility of the residual trace remains as a possible failure.
```
