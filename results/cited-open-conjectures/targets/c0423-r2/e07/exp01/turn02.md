```python
from ctypes import CDLL, Structure, POINTER, byref, c_int, c_char_p, c_void_p
from ctypes.util import find_library
from decimal import Decimal, localcontext
from math import gcd, isqrt, prod
from shutil import which
from subprocess import run, DEVNULL
from sympy import primerange, sqrt_mod

A = 5963006512550718759164254884728104465982384642510986707859139761391
M = 14187784967830709134353003053873250674066548007363693446520024201160
with localcontext() as ctx:
    ctx.prec = 920
    e = Decimal(2000).exp()
    lo = int(e.next_minus())
    assert lo == int(e.next_plus())
p = lo + 1 + (A-lo-1) % M + 24*M
t = 2*p
W = isqrt(t)//5

class MPZ(Structure):
    _fields_ = [('alloc', c_int), ('size', c_int), ('limbs', c_void_p)]

lib = CDLL(find_library('gmp'))
init, clear = lib.__gmpz_init, lib.__gmpz_clear
setstr, prptest = lib.__gmpz_set_str, lib.__gmpz_probab_prime_p
init.argtypes = clear.argtypes = [POINTER(MPZ)]
setstr.argtypes = [POINTER(MPZ), c_char_p, c_int]
prptest.argtypes = [POINTER(MPZ), c_int]

def prp(n):
    z = MPZ()
    init(byref(z))
    try:
        assert setstr(byref(z), format(n, 'x').encode(), 16) == 0
        return prptest(byref(z), 12)
    finally:
        clear(byref(z))

def split_norm(n):
    if n == 2:
        return 1, 1
    assert n % 4 == 1
    for a in range(2, 256):
        r = pow(a, (n-1)//4, n)
        if r*r % n != n-1:
            continue
        x, y = n, min(r, n-r)
        while y*y > n:
            x, y = y, x % y
        z = isqrt(n-y*y)
        if y*y+z*z == n:
            return y, z
    return None

def mul(U, V):
    a,b = U
    c,d = V
    return a*c-b*d, a*d+b*c

def certify_P(U, w):
    u,v = map(abs, U)
    assert u*u+v*v+25*w*w == t
    if u % 2 == 0:
        u,v = v,u
    if u % 5 != 1:
        u = -u
    if v % 5 != 1:
        v = -v
    assert u%10 == (v+5*w)%10 == (v-5*w)%10 == 1
    x,y,z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
    assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == (p-1)//10
    return x,y,z

primes = list(map(int, primerange(2, 50001)))
limit = 16384
hits = [[] for _ in range(limit+1)]
for q in primes:
    if q == 5:
        continue
    root = sqrt_mod(t % q, q)
    if root is None:
        continue
    r = int(root)*pow(5,-1,q) % q
    for start in {r, (-r)%q}:
        for j in range(start, limit+1, q):
            hits[j].append(q)

undecided = []
for w in range(29, limit+1):
    m = t-25*w*w
    R, fac = m, []
    blocked = False
    for q in hits[w]:
        k = 0
        while R % q == 0:
            R //= q
            k += 1
        fac.append((q,k))
        if q%4 == 3 and k%2:
            blocked = True
            break
    if blocked or R%4 == 3:
        continue
    if isqrt(R)**2 == R:
        U = (isqrt(R), 0)
    elif prp(R):
        U = split_norm(R)
    else:
        U = None
    if U is None:
        undecided.append(w)
        continue
    for q,k in fac:
        if q%4 == 3:
            U = mul(U, (q**(k//2),0))
        else:
            base = split_norm(q)
            for _ in range(k):
                U = mul(U, base)
    xyz = certify_P(U,w)
    print("small witness: w, factors stripped, remaining cofactor bit length =", w, fac, R.bit_length())
    print("unresolved earlier w above forced prefix:", len(undecided), undecided[:80])
    print("exact (x,y,z) =", xyz, flush=True)
    break
else:
    print("no small witness certified through", limit, flush=True)

# For an exact divisor sum, visit survivors in a proof-friendly order:
# force a fully factored L > sqrt(t) to divide m_w-1, then prove m_w prime.
qs = []
for q in primes:
    if q <= 5 or (t-1)%q == 0:
        continue
    if pow((t-1)%q,(q-1)//2,q) == 1:
        qs.append(q)
        if len(qs) == 22:
            break
L, exponent = prod(qs), 1
while L <= isqrt(t):
    L *= qs[0]
    exponent += 1
mods = [qs[0]**exponent] + qs[1:]
terms = []
for q,mod in zip(qs,mods):
    r = int(sqrt_mod((t-1)%q,q))*pow(5,-1,q) % q
    h = q
    while h < mod:
        h = min(h*h,mod)
        r = (r - (25*r*r-t+1)*pow(50*r,-1,h)) % h
    assert (25*r*r-t+1)%mod == 0
    d = L//mod
    terms.append(r*d*pow(d,-1,mod) % L)
w = sum(terms)%L
steps = [(-2*a)%L for a in terms]
tried = 0
for i in range(1<<len(qs)):
    if i:
        bit = (i & -i).bit_length()-1
        gray = i^(i>>1)
        w = (w + (steps[bit] if (gray>>bit)&1 else -steps[bit])) % L
    if not (28 < w <= W and w%2):
        continue
    m = t-25*w*w
    assert (m-1)%L == 0 and L*L > m
    tried += 1
    if not prp(m):
        continue
    fermat = {}
    bases = []
    for q in qs:
        for a in range(2,256):
            if a not in fermat:
                fermat[a] = pow(a,m-1,m) == 1
            if fermat[a] and gcd(pow(a,(m-1)//q,m)-1,m) == 1:
                bases.append(a)
                break
        else:
            break
    if len(bases) != len(qs):
        continue
    assert prod(mods) == L and all(all(q%d for d in range(2,isqrt(q)+1)) for q in qs)
    assert m%4 == 1
    certify_P(split_norm(m),w)
    print("Pocklington-certified residual: Gray index, admissible tried =", i, tried)
    print("w =", w)
    print("q list, first exponent, Pocklington bases =", qs, exponent, bases)
    print("exact divisor sum = 2; signed w contribution to r_f(t) = 16", flush=True)
    break
else:
    print("proof-friendly sieve exhausted without certificate", tried, flush=True)

for delta in (-1,1):
    r = p+delta
    F = []
    for q in primes:
        k = 0
        while r%q == 0:
            r //= q
            k += 1
        if k:
            F.append((q,k))
    print("p%+d"%delta, "small factors:", F, "cofactor bits, GMP PRP flag:", r.bit_length(), prp(r))
perl = which('perl')
print("Perl MPU/GMP primality prover installed:", bool(perl and
      run([perl,'-MMath::Prime::Util::GMP','-e','1'],stdout=DEVNULL,stderr=DEVNULL).returncode == 0))
```
