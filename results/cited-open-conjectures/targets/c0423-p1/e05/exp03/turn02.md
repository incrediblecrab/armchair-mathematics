```python
from math import gcd, isqrt, prod
from time import monotonic
from ctypes import CDLL, Structure, POINTER, byref, c_int, c_void_p, c_char_p, create_string_buffer
from ctypes.util import find_library
from sympy import sieve
from sympy.ntheory.modular import crt

# Test K=63, beyond the previously reported least w of 32.
K, start, span = 63, 0, 1 << 21
deadline = monotonic() + 260
c = 25*K*K
qs = [int(q) for q in sieve.primerange(5*K+1, 5000) if q % 4 == 3][:K]
assert len(qs) == K
D = 2*qs[0]
B = 105*prod(q*q for q in qs)
a = B.bit_length()+32
F = 1 << a
r = next(s for s in (13, 11, 17, 19, 23) if gcd(s, B*D*(D-c)) == 1)
b, G = 0, 1
while G < F:
    b, G = b+1, G*r

A, M = map(int, crt([5, 21, F, G] + [q*q for q in qs],
                    [2, 1, 1, D-c] + [25*w*w-c+q for w,q in enumerate(qs)]))
assert M == B*F*G and (A+c) % D == M % D == 0
p0, step = (A+c)//D, M//D
assert F**3 > 4*(A+M*(start+span)) and G**3 > 4*(p0+step*(start+span))

modpow = pow
libname = find_library("gmp")
if libname:
    lib = CDLL(libname)
    class Z(Structure):
        _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]
    def bind(name, args, result=None):
        f = getattr(lib, "__gmpz_"+name)
        f.argtypes, f.restype = args, result
        return f
    Zp = POINTER(Z)
    init = bind("init", [Zp])
    setstr = bind("set_str", [Zp, c_char_p, c_int], c_int)
    getstr = bind("get_str", [c_void_p, c_int, Zp], c_void_p)
    expmod = bind("powm", [Zp, Zp, Zp, Zp])
    xg, eg, ng, yg = [Z() for _ in range(4)]
    for v in (xg, eg, ng, yg):
        init(byref(v))
    buf = create_string_buffer((A+M*(start+span)).bit_length()//4+8)
    def modpow(base, exponent, modulus):
        for v, value in ((xg, base), (eg, exponent), (ng, modulus)):
            assert setstr(byref(v), format(value, "x").encode(), 16) == 0
        expmod(byref(yg), byref(xg), byref(eg), byref(ng))
        getstr(buf, 16, byref(yg))
        return int(buf.value, 16)
    assert modpow(5, 132, 997) == pow(5, 132, 997)

def excludes_split(N, H):
    assert (N-1) % H == 0 and H**3 > 4*N
    product, total = divmod((N-1)//H, H)
    disc = total*total-4*product
    return disc < 0 or isqrt(disc)**2 != disc

ok = bytearray(b"\1")*span
for s in sieve.primerange(2, 2000000):
    s = int(s)
    for v, d in ((A,M), (p0,step)):
        ds = d % s
        if not ds:
            assert v % s
            continue
        i = (-v*pow(ds,-1,s)-start) % s
        if i < span:
            ok[i::s] = bytes(1+(span-1-i)//s)

tested = ell_primes = 0
print("K, bits, GMP, sieve survivors:", K, M.bit_length(), bool(libname), sum(ok), flush=True)
for i, alive in enumerate(ok):
    if not alive:
        continue
    j = start+i
    if monotonic() > deadline:
        print("Time limit; next untested CRT index:", j)
        break
    tested += 1
    ell = A+M*j
    root = modpow(5, (ell-1)//4, ell)
    if root*root % ell != ell-1 or not excludes_split(ell,F):
        continue
    ell_primes += 1
    p = p0+step*j
    if not excludes_split(p,G):
        continue
    for g in range(2,100):
        h = modpow(g,(p-1)//r,p)
        if h != 1:
            break
    else:
        continue
    if pow(h,r,p) != 1 or gcd(h-1,p) != 1:
        continue

    t = D*p
    n = (t-2)//20
    assert t == ell+c == 20*n+2 and n % 21 == 1 and p > max(qs)
    assert all((t-25*w*w) % (q*q) == q for w,q in enumerate(qs))
    U,V = ell,min(root,ell-root)
    while V*V > ell:
        U,V = V,U%V
    u,v = V,isqrt(ell-V*V)
    assert u*u+v*v == ell
    if u % 2 == 0:
        u,v = v,u
    u = u if u % 5 == 1 else -u
    v = v if v % 5 == 1 else -v
    x,y,z = (u-1)//10,(v+5*K-1)//10,(v-5*K-1)//10
    assert y-z == K and x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
    print("Certified K,j,a,r,b,g:", K,j,a,r,b,g)
    print("q endpoints; digits of n; n mod 420:", qs[0],qs[-1],len(str(n)),n%420)
    print("Squarefree factorization: t=2*q[0]*p; p=(A+M*j+c)/D")
    print("Blocked slices:", K, "first success:", abs(y-z), "r2(ell):", 8)
    break
else:
    print("Interval exhausted; next CRT index:", start+span)
print("Modular candidates tested; endpoint primes certified:", tested, ell_primes)
```
