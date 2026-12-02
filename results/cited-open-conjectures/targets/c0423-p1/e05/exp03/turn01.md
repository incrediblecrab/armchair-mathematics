```python
from math import gcd, isqrt, prod
from importlib.util import find_spec
from shutil import which
from sympy import primerange
from sympy.ntheory.modular import crt

if find_spec("gmpy2"):
    from gmpy2 import powmod
else:
    powmod = pow

K = 21
c = 25*K*K
qs = list(primerange(5*K + 1, 2000))
qs = [q for q in qs if q % 4 == 3][:K]
assert len(qs) == K
D = 2*qs[0]

# Seek t = D*p. Large known factors of ell-1 and p-1 let us
# prove both primalities without trusting a probable-prime test.
B = 105*prod(q*q for q in qs)
a = B.bit_length() + 32
F = 2**a
r = 13
assert gcd(r, B*D*(D-c)) == 1
b, G = 0, 1
while G < F:
    b += 1
    G *= r

mods = [5, 21, F, G] + [q*q for q in qs]
vals = [2, 1, 1, D-c] + [25*w*w-c+q for w,q in enumerate(qs)]
A, M = map(int, crt(mods, vals))
assert M == B*F*G and (A+c) % D == M % D == 0
p0, step = (A+c)//D, M//D

# If every prime divisor is 1 mod H and H^3 > 4N, a composite N
# must be (1+iH)(1+jH), with i+j < H. Recover i+j and ij exactly.
def excludes_split(N, H):
    assert (N-1) % H == 0 and H**3 > 4*N
    ij, i_plus_j = divmod((N-1)//H, H)
    disc = i_plus_j*i_plus_j - 4*ij
    return disc < 0 or isqrt(disc)**2 != disc

limit = 1 << 21
ok = bytearray(b"\x01")*limit
for s in primerange(2, 50000):
    for v, d in ((A,M), (p0,step)):
        if d % s == 0:
            assert v % s != 0
            continue
        j0 = -v*pow(d, -1, s) % s
        ok[j0::s] = bytes(1 + (limit-1-j0)//s) if j0 < limit else b""

for j, alive in enumerate(ok):
    if not alive:
        continue
    ell, p = A + M*j, p0 + step*j
    root = int(powmod(5, (ell-1)//4, ell))
    if root*root % ell != ell-1 or not excludes_split(ell, F):
        continue
    # The fourth-root check forces each prime divisor of ell to be 1 mod F.
    # This order test likewise forces each prime divisor of p to be 1 mod G.
    for g in range(2, 100):
        h = int(powmod(g, (p-1)//r, p))
        if h == 1:
            continue
        certified = pow(h,r,p) == 1 and gcd(h-1,p) == 1 and excludes_split(p,G)
        break
    else:
        certified = False
    if not certified:
        continue

    t = D*p
    n = (t-2)//20
    assert t == ell+c == 20*n+2 and n % 21 == 1
    assert len({2, qs[0], p}) == 3
    assert all((t-25*w*w) % (q*q) == q for w,q in enumerate(qs))

    u, v = ell, min(root, ell-root)
    while v*v > ell:
        u, v = v, u % v
    u, v = v, isqrt(ell-v*v)
    assert u*u+v*v == ell
    if u % 2 == 0:
        u, v = v, u
    u = u if u % 5 == 1 else -u
    v = v if v % 5 == 1 else -v
    x, y, z = (u-1)//10, (v+5*K-1)//10, (v-5*K-1)//10
    assert y-z == K and x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n

    print("K, CRT index j, exponents a,b, order-test bases:", K,j,a,b,5,g)
    print("q_w:", qs)
    print("ell:", ell)
    print("squarefree t = 2 *", qs[0], "*", p)
    print("n:", n)
    print("P witness:", (x,y,z))
    print("blocked slices:", K, "first successful slice:", abs(y-z))
    break
else:
    print("No certified prime pair through CRT index", limit-1)
print("Available for scaling: gp =", which("gp"), "python-flint =", bool(find_spec("flint")),
      "gmpy2 =", bool(find_spec("gmpy2")))
```
