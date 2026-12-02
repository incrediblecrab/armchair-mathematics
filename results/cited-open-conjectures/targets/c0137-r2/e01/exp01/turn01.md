```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, prod
import ast, ctypes.util, shutil, signal, subprocess, time
import sympy as S

start = time.monotonic()
x = S.Symbol("x")
degrees = (144, 192, 240, 288, 360, 480)
phi = [0] + list(map(int, S.sieve.totientrange(1, 2501)))
pairs = [(n, m) for d in degrees
         for n, m in combinations([k for k in range(3, 2501) if phi[k] == d], 2)
         if m > 500 and gcd(n, m) == 1]
seed = (241, 1050)
pairs.remove(seed)
pairs.insert(0, seed)

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None
gp = shutil.which("gp")
backend = "python-flint" if fmpz_poly else ("PARI/GP" if gp else "SymPy")
print("backend:", backend, "libraries:", {k: ctypes.util.find_library(k) for k in ("flint", "ntl", "pari")},
      "eligible pairs:", sorted(Counter(phi[n] for n, m in pairs).items()), flush=True)

# D[j] has ascending coefficients and satisfies D[j](x+1/x) = x^j + x^-j.
D = [[2], [0, 1]]
for j in range(2, 241):
    a = [0] + D[-1]
    for i, b in enumerate(D[-2]):
        a[i] -= b
    D.append(a)

@cache
def trace(k):
    a = list(map(int, S.cyclotomic_poly(k, x, polys=True).all_coeffs()))
    r = len(a) // 2
    assert len(a) == 2*r+1 and a == a[::-1]
    h = [a[r]] + [0]*r
    for j in range(1, r+1):
        if a[r-j]:
            for i, b in enumerate(D[j]):
                h[i] += a[r-j]*b
    return tuple(reversed(h))

@cache
def cyclo_traces(r):
    # phi(j)<=480 permits at most five distinct primes (six give phi>=5760).
    # Thus j/phi(j)<= (2*3*5*7*11)/(1*2*4*6*10) = 77/16, so j<=2310.
    return {trace(j): j for j in range(3, 2311) if phi[j] == 2*r}

def factor(a):
    if fmpz_poly:
        c, fs = fmpz_poly(a[::-1]).factor()
        return int(c), [(tuple(map(int, list(h)[::-1])), int(e)) for h, e in fs]
    if gp:
        script = ("F=factor(Pol(" + str(list(a)) + "));"
                  'for(i=1,matsize(F)[1],print(Vec(F[i,1]),"|",F[i,2]));quit\n')
        out = subprocess.run([gp, "-q", "-f"], input=script, text=True, capture_output=True,
                             check=True, timeout=max(1, 270-(time.monotonic()-start)))
        if out.stderr.strip():
            raise RuntimeError(out.stderr)
        fs = []
        for line in out.stdout.splitlines():
            v, e = line.split("|")
            v = tuple(ast.literal_eval(v))
            if len(v) > 1:
                g = gcd(*v) * (1 if v[0] > 0 else -1)
                fs.append((tuple(z//g for z in v), int(e)))
        return a[0] // prod(v[0]**e for v, e in fs), fs
    c, fs = S.Poly.from_list(a, x, domain=S.ZZ).factor_list()
    return int(c), [(tuple(map(int, h.all_coeffs())), int(e)) for h, e in fs]

def sign_witness(a):
    # A real embedding with -2 < alpha < 2 proves the quadratic lift irreducible.
    prev = None
    for t in range(-16, 17):
        z, den = a[0], 1
        for b in a[1:]:
            den *= 8
            z = t*z + b*den
        s = (z > 0) - (z < 0)
        if s == 0 and -16 < t < 16:
            return (t, t, 0, 0)
        if prev is not None and prev*s < 0:
            return (t-1, t, prev, s)
        prev = s

def timeout(*_):
    raise TimeoutError
signal.signal(signal.SIGALRM, timeout)

stats = Counter()
with_cyclo = Counter()
lift_proved = Counter()
done = 0
try:
    signal.setitimer(signal.ITIMER_REAL, max(1, 273-(time.monotonic()-start)))
    for base in range(0, len(pairs), 30):
        for n, m in pairs[base:base+30]:
            H = tuple(b+c for b, c in zip(trace(n), trace(m), strict=True))
            c, fs = factor(H)
            check = S.Poly(c, x, domain=S.ZZ)
            marked, unmarked = [], []
            for h, e in fs:
                check *= S.Poly.from_list(h, x, domain=S.ZZ)**e
                assert h[0] > 0 and gcd(*h) == 1
                j = cyclo_traces(len(h)-1).get(h) if h[0] == 1 else None
                if j is None:
                    unmarked.append((h, e))
                else:
                    marked.append((j, e))
            assert tuple(check.all_coeffs()) == H
            u = sum(e for h, e in unmarked)
            d = phi[n]
            stats[d, u] += 1
            with_cyclo[d] += bool(marked)
            witness = sign_witness(unmarked[0][0]) if u == 1 else None
            lift_proved[d] += witness is not None
            done += 1
            if (n, m) == seed:
                print("SEED: scalar", c, "cyclotomic (index,multiplicity)", marked,
                      "unmarked (degree,LC,multiplicity)", [(len(h)-1,h[0],e) for h,e in unmarked],
                      "lift sign witness (numerators over 8, signs):", witness, flush=True)
            if u >= 2:
                print("COUNTEREXAMPLE:", (n, m), "scalar:", c, "marked:", marked,
                      "unmarked (descending trace coefficients, multiplicity):", unmarked, flush=True)
                break
        else:
            print("batch finished:", done, "/", len(pairs), "elapsed seconds:", round(time.monotonic()-start,1), flush=True)
            continue
        break
except (TimeoutError, subprocess.TimeoutExpired):
    print("Time budget reached at pair", pairs[done] if done < len(pairs) else None)
finally:
    signal.setitimer(signal.ITIMER_REAL, 0)
print("completed prefix:", done, "counts (totient, unmarked multiplicity):", sorted(stats.items()),
      "pairs with cyclotomic factors:", sorted(with_cyclo.items()),
      "single lifts proven irreducible by signs:", sorted(lift_proved.items()), flush=True)
```
