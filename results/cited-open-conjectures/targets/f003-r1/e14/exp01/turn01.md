```python
from pathlib import Path
from shutil import which
from subprocess import run, TimeoutExpired
from importlib.util import find_spec
from functools import cache
from fractions import Fraction
from collections import Counter
from math import factorial, gcd, lcm, prod

gap = which("gap")
sage = which("sage")
print("Installed arithmetic backends:", {k: bool(v) for k, v in
      [("gap", gap), ("sage", sage), ("libgap", find_spec("libgap"))]})
for root in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")):
    if root.is_dir():
        print("Matching table resources:", [p.name for p in root.iterdir()
              if any(x in p.name.lower() for x in ("ctbl", "ctprim", "j4", "fi23", "atlasrep"))])

if gap or sage:
    src = r'''
if LoadPackage("ctbllib") <> fail then
  for gn in ["J4","Fi23"] do
    g := CharacterTable(gn);;
    o := OrdersClassRepresentatives(g);;
    nm := ClassNames(g);;
    cen := SizesCentralizers(g);;
    if gn = "J4" then
      wanted := 11^3*5*48;; primes := [2,11];;
    else
      wanted := Factorial(12);; primes := [2,3];;
    fi;
    rem := Filtered([1..Length(o)],i->Set(FactorsInt(o[i]))=primes);;
    Print(gn," ambient (name,order,centralizer): ",
          List(rem,i->[nm[i],o[i],cen[i]]),"\n");
    for id in Maxes(g) do
      l := CharacterTable(id);;
      if l <> fail and Size(l)=wanted then
        ol := OrdersClassRepresentatives(l);;
        nl := ClassNames(l);;
        cl := SizesCentralizers(l);;
        loc := Filtered([1..Length(ol)],i->Set(FactorsInt(ol[i]))=primes);;
        f := GetFusionMap(l,g);;
        Print("Subgroup ",id," local (index,name,order,centralizer): ",
              List(loc,i->[i,nl[i],ol[i],cl[i]]),"\n");
        if f <> fail then
          Print("Stored fusion on those indices: ",List(loc,i->nm[f[i]]),"\n");
        else
          Print("No stored fusion for this identifier.\n");
        fi;
      fi;
    od;
  od;
fi;
QUIT;
'''
    try:
        p = run(([gap] if gap else [sage, "-gap"]) + ["-q", "-b", "-T"],
                input=src, text=True, capture_output=True, timeout=100)
        print(p.stdout, p.stderr)
    except TimeoutExpired as e:
        print("Table lookup timed out:", e.stdout)

# Independent local ledger. Identify classes by cycle type, not by a guessed
# Fi23 class label. The beta-number recursion computes ordinary S12 characters.
def partitions(n, cap=12):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,) + tail

@cache
def mn(beta, cycles):
    if not cycles:
        return int(beta == tuple(range(11, -1, -1)))
    r, rest = cycles[0], cycles[1:]
    total = 0
    for b in beta:
        a = b-r
        if a >= 0 and a not in beta:
            nxt = tuple(sorted((set(beta)-{b}) | {a}, reverse=True))
            total += (-1)**sum(a < x < b for x in beta) * mn(nxt, rest)
    return total

P = list(partitions(12))
betas = [tuple((lam[i] if i < len(lam) else 0)+11-i for i in range(12))
         for lam in P]
cols = {mu: tuple(mn(b, mu) for b in betas) for mu in P}
one = (1,)*12
degrees = cols[one]
N = factorial(12)
def z(mu):
    return prod(r**m * factorial(m) for r, m in Counter(mu).items())
assert sum(d*d for d in degrees) == N
assert all(sum(a*a for a in cols[mu]) == z(mu) for mu in P)

def power(mu, b):
    return tuple(sorted((r//gcd(r,b) for r in mu for _ in range(gcd(r,b))),
                        reverse=True))
def coeff(mu, h):
    v = Fraction(N, z(mu)**2) * sum(Fraction(a*a*t, d)
        for a,t,d in zip(cols[mu], cols[h], degrees))
    assert v.denominator == 1 and v >= 0
    return int(v)

for n in (6,12,18,24):
    ledger = []
    for mu in P:
        if lcm(*mu) != n:
            continue
        assert coeff(mu, one) == N//z(mu)
        b = n//2
        k = coeff(mu, power(mu,b))
        ledger.append((".".join(map(str,mu)), b, k))
    print("S12 order", n, "(cycle type, exponent, exact local coefficient):", ledger)
```
