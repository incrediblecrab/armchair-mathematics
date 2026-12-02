```python
from ctypes.util import find_library
from decimal import Decimal, localcontext
from importlib.metadata import distributions
from itertools import product
from math import gcd, isqrt, prod
from shutil import which
from subprocess import run, PIPE
from sympy import divisors, factorint, isprime, primerange, n_order

A = 5963006512550718759164254884728104465982384642510986707859139761391
M = 14187784967830709134353003053873250674066548007363693446520024201160
with localcontext() as ctx:
    ctx.prec = 920
    e = Decimal(2000).exp()
    lo = int(e.next_minus())
    assert lo == int(e.next_plus())
N = lo + 1 + (A-lo-1) % M + 24*M
root = isqrt(N)
print("Target prime-proof size:", N.bit_length(), "bits; N mod 32:", N%32)
print("Provers on PATH:", {x: which(x) for x in
      ("gp", "flint", "aprcl", "ecpp", "pfgw", "yafu", "MathKernel", "WolframKernel",
       "Magma", "julia", "Singular", "gap", "R", "gcc", "g++", "pkg-config") if which(x)})
print("Relevant shared libraries:", {k: v for k in
      ("pari", "pari-gmp-tls", "pari-gmp", "flint", "flint-arb", "ecm", "gmp", "gmpxx",
       "ntl", "mpfr") if (v := find_library(k))})
if which("ldconfig"):
    out = run(["ldconfig","-p"], stdout=PIPE, text=True, check=True).stdout
    print("Other registered proof libraries:",
          [x.strip() for x in out.splitlines() if any(s in x.lower() for s in ("pari", "flint", "ecpp", "primo"))])
print("Installed arithmetic packages:", sorted(d.metadata["Name"] for d in distributions()
      if any(s in (d.metadata["Name"] or "").lower() for s in
             ("pari", "flint", "primal", "ecpp", "gmp", "sage", "prime", "numbertheory"))))
if which("pkg-config"):
    print("GMP development files:", run(["pkg-config","--cflags","--libs","gmp"],
          stdout=PIPE, text=True).stdout.strip())

# Feasibility of a deterministic cyclotomic primality certificate for this N:
# s = product of primes q with q-1 dividing T. Exact final division needs s > sqrt(N).
# Do not count this size condition itself as a primality test.
prime_cache = {}
def prime(q):
    if q not in prime_cache:
        prime_cache[q] = bool(isprime(q))
    return prime_cache[q]

best = []
for a,b,c,d,e,f,g,h in product(range(1,8),range(1,5),range(1,4),
                               range(3),range(2),range(2),range(2),range(2)):
    T = 2**a*3**b*5**c*7**d*11**e*13**f*17**g*19**h
    if T > 300_000_000:
        continue
    Q = [int(u)+1 for u in divisors(T) if u%2 == 0 and prime(int(u)+1)]
    s = prod(Q)
    if s > root:
        best.append((T, s.bit_length(), len(Q), max(Q)))
print("Smallest feasible T (T, bits of s, number of q, largest q):", sorted(best)[:8])
if best:
    T = min(best)[0]
    Q = [int(u)+1 for u in divisors(T) if u%2 == 0 and prime(int(u)+1)]
    print("T factorization:", factorint(T))
    print("Quartic-character synchronization anchor:",
          next((q for q in Q if q%4==1 and pow(N%q,(q-1)//2,q)==q-1), None))
    counts = {}
    for q in Q:
        assert gcd(q,N)==1
        for ell,k in factorint(q-1).items():
            r = int(ell**k)
            counts[r] = counts.get(r,0)+1
    print("Maximal prime-power character orders and multiplicities:", sorted(counts.items()))
    print("Odd-order synchronization anchors:",
          {int(ell): next((q for q in Q if (q-1)%ell==0 and
                     pow(N%q,(q-1)//int(ell),q)!=1),None) for ell in factorint(T) if ell>2})
```

