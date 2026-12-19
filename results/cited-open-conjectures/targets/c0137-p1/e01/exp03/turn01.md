```python
from collections import Counter
import signal
import sympy as s

x = s.symbols("x")
p = 503
phi = lambda n: s.Poly(s.cyclotomic_poly(n, x, polys=True).all_coeffs(), x, domain=s.ZZ)
f = phi(462) + phi(2*p)
C = f.gcd(s.Poly(x**(p-121)-1, x))
R = f.exquo(C)
print("seed: degree, f(1), f(-1), cyclotomic part:",
      f.degree(), f.eval(1), f.eval(-1), C.as_expr(), flush=True)

def subset_sums(exponents):
    a = [0]
    for e in exponents:
        a += [i+e for i in a]
    return a

F = Counter(subset_sums([3, 7, 11, 231]) + subset_sums([21, 33, 77, p]))
v = s.Poly(s.prod(1+x**i for i in (1, 21, 33, 77)), x)
assert v*f == s.Poly.from_dict({(i,): c for i, c in F.items()}, x, domain=s.ZZ)
D = max(F)
excess = sum(c*(c-1) for c in F.values()) - 2
print("F: degree, F(1), sum of squares, interior excess:",
      D, sum(F.values()), sum(c*c for c in F.values()), excess, flush=True)
assert excess == 2

# L[i]=W_i, H[i]=W_{D-i}. At step k the two new coefficients
# must satisfy L[k] + 2*H[k] = target minus the known convolution.
states = [({0: 2}, {0: 1}, excess)]
for k in range(1, (D-1)//2+1):
    target = sum(c*F[D-k+i] for i, c in F.items() if i <= k)
    new = []
    for L, H, budget in states:
        need = target - sum(c*H.get(k-i, 0) for i, c in L.items() if i)
        for h in (-1, 0, 1, 2):
            l = need - 2*h
            cost = l*(l-1) + h*(h-1)
            if cost <= budget:
                new.append((L | ({k:l} if l else {}),
                            H | ({k:h} if h else {}), budget-cost))
    states = new
    if k in (3, 7, 11, 20, 21, 22, 30, 40, 60, 100, 150, 250):
        print("depth, prefix states, unspent budgets:",
              k, len(states), dict(Counter(b for _, _, b in states)), flush=True)
    if len(states) == 1 and states[0][2] == 0:
        L, H, _ = states[0]
        assert all(L.get(i, 0) == F[i] and H.get(i, 0) == F[D-i]
                   for i in range(k+1))
        print("unique true prefix with defect spent at depth", k,
              "; interior coefficients now binary on both sides", flush=True)
        break
else:
    print("surviving outer prefixes", len(states), flush=True)

def timed_out(signum, frame):
    raise TimeoutError

signal.signal(signal.SIGALRM, timed_out)
signal.alarm(200)
try:
    unit, factors = R.factor_list()
    print("direct ZZ factorization: unit, (degree,multiplicity):",
          unit, [(g.degree(), e) for g, e in factors], flush=True)
    assert s.prod(g**e for g, e in factors)*unit == R
    if sum(e for _, e in factors) > 1:
        G = factors[0][0]
        print("split G, R/G (descending coefficient lists):",
              G.all_coeffs(), R.exquo(G).all_coeffs(), flush=True)
except TimeoutError:
    print("direct factor_list exceeded 200 s; prefix result above is independent", flush=True)
finally:
    signal.alarm(0)
```
