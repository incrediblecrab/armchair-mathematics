```python
from math import gcd
from collections import Counter
import sympy as s

x = s.symbols("x")
X = s.Poly(x, x, domain=s.ZZ)

# At a torsion zero, |z+1/z| >= 1/2 at every conjugate z.
# For any order N there is a unit a with |a-N/4| <= 2:
# nearest (N +/- 1)/4 if N odd; odd (N/2 +/- 1)/2 if N=2 mod 4;
# N/4+1 if 8|N; N/4+2 otherwise when 4|N.
# Thus |2cos(2*pi*a/N)| <= 8*pi/N < 1/2 for N >= 51.
orders = {}
for N in range(1, 51):
    modulus = s.cyclotomic_poly(N, x, polys=True)
    powers = [(X**a).rem(modulus) for a in range(N)]
    def at(a):
        return powers[a % N]
    u, du = at(1)+at(-1), at(1)-at(-1)
    for r in range(N):
        v, dv = at(r)+at(-r), at(r)-at(-r)
        if not (u*v-1).rem(modulus).is_zero:
            continue
        # The logarithmic derivative is A+pB. Determine *all* p making it zero.
        A, B = (du*v).rem(modulus), (u*dv).rem(modulus)
        if B.is_zero:
            multiple_at = "all" if A.is_zero else None
        else:
            c = -A.nth(B.degree()) / B.LC()
            multiple_at = c if (A+c*B).is_zero else None
        orders.setdefault(N, []).append((r, multiple_at))
print("All torsion zeros: order in x -> (p residue, derivative vanishes only at p=...); None=never")
print(orders)
assert all(N in (3, 6, 24) for N in orders)
assert all(c != "all" and (c is None or c < 5 or not s.isprime(c) or c % N != r)
           for N, rows in orders.items() for r, c in rows)

# Exact mod-4 obstruction to splitting under u=x+1/x, t=u^2-2.
# P=u*L_p(u)-1=(u^2-1)*C(u)^eps*H(u^2-2), C=u^4-4u^2+1.
# If H is irreducible and t+2 is a square in its field, H(u^2-2)
# must be a signed norm (-1)^deg(f) f(u)f(-u); so must P/C^eps.
# For monic even F of degree 2k let g be the mod-2 square root of F.
# Its signed-norm defect (F-(-1)^k*g(u)g(-u))/2 mod 2 is independent
# of the integer lift of g. Compute the defect using binary polynomials.
def sq(a):
    return int.from_bytes(bytes_spread(a), "little")
spread = [sum(((v >> i) & 1) << (2*i) for i in range(8)).to_bytes(2, "little")
          for v in range(256)]
def bytes_spread(a):
    return b"".join(spread[b] for b in a.to_bytes((a.bit_length()+7)//8, "little"))

limit = 3001
L = [0, 2]  # binary coefficient encodings of L_0=2, L_1=u, modulo 2
for i in range(2, (limit+1)//2+1):
    L.append((L[-1] << 1) ^ L[-2])

def quotient(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length()-b.bit_length()
        q ^= 1 << shift
        a ^= b << shift
    assert a == 0
    return q

summary = Counter()
for p in s.primerange(5, limit+1):
    m = (p-1)//2
    a, b = L[m+1], L[m]
    eps = int(any(r == p % 24 for r, _ in orders[24]))
    # P=L_(m+1)^2+L_m^2-5, with a+b+1 a lift of its mod-2 square root.
    defect_P = (sq(b) ^ b) if m % 2 == 0 else (sq(b) ^ a ^ 1)
    # C's defect is u^2; sqrt(C mod 2)=u^2+1.
    expected = (sq(quotient(a ^ b ^ 1, 0b101)) << 2) if eps else 0
    obstruction = defect_P ^ expected
    assert bool(obstruction) == (p != 5)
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
        witness = "pure cyclotomic"
    summary[eps, witness] += 1
print("Mod-4 norm obstruction counts through", limit, "(eps, witness):", dict(summary))
```
