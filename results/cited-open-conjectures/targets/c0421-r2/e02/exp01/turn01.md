```python
from collections import Counter
from sympy import primerange

def first_hit(p, s):
    # h_r = r! Q_r(-s^2); r! is a unit throughout the tested range.
    c = -s*s % p
    a = b = 1
    for r in range(1, (p-1)//2):
        a, b = b, ((2*r+1)*(c if r & 1 else 1)*b - r*r*a) % p
        if b == 0:
            return r+1
    return 0  # survivor; rows 0 and 1 both equal 1

def certify_survivor(p, s):
    # Recompute unscaled Q_r by Bonnet's recurrence and take their product.
    n, c = (p-1)//2, -s*s % p
    assert pow(c, n, p) == p-1
    inv = [0, 1] + [0]*(n-1)
    a = b = product = 1
    for k in range(2, n+1):
        inv[k] = -(p//k)*inv[p % k] % p
        a, b = b, ((2*k-1)*(1 if k & 1 else c)*b - (k-1)*a)*inv[k] % p
        product = product*b % p
    assert product != 0
    return s, c, product

primes = [p for p in primerange(5001, 50001) if p % 4 == 3]
rows = {p: {} for p in primes}
passed, failed, witnesses = [], [], {}
prefix = [len(primes), 0, 0, 0]
for p in primes:
    for s in (1, 2, 3):
        rows[p][s] = r = first_hit(p, s)
        if not r:
            failed.append(p)
            witnesses[p] = certify_survivor(p, s)
            break
        prefix[s] += 1
    else:
        passed.append(p)
print("primes hitting first k columns, k=0,1,2,3:", prefix, flush=True)

# Choose controls without looking at any held-out column.
# Match without replacement, within residue class mod 24, nearest prime first.
unused = set(failed)
pairs = []
for p in passed:
    q = min((q for q in unused if q % 24 == p % 24),
            key=lambda q: (abs(q-p), q))
    unused.remove(q)
    pairs.append((p, q))

held = range(4, 21)
def score(p):
    return sum(bool(rows[p][s]) for s in held)

counterexamples = []
for p, q in pairs:
    for t in (p, q):
        rows[t].update((s, first_hit(t, s)) for s in held)
    s = next((s for s in held if not rows[p][s]), 21)
    n = (p-1)//2
    while s <= n and s not in rows[p]:
        rows[p][s] = first_hit(p, s)
        if not rows[p][s]:
            break
        s += 1
    if s <= n:
        witnesses[p] = certify_survivor(p, s)
    else:
        # s=1,...,n enumerates each nonresidue -s^2 exactly once.
        assert all(2 <= rows[p][i] <= n for i in range(1, n+1))
        counterexamples.append(p)
        print("COUNTEREXAMPLE p, first vanishing row in s=1..n order:",
              p, [rows[p][i] for i in range(1, n+1)], flush=True)

assert len(witnesses) + len(counterexamples) == len(primes)
print("certified survivor primes:", len(witnesses), "counterexamples:", counterexamples)
for label, group in (("passed", passed), ("controls", [q for p, q in pairs])):
    print(label, "held-out hits / tested:", sum(map(score, group)), "/", 17*len(group),
          "hits by s=4..20:", [sum(bool(rows[p][s]) for p in group) for s in held])
diff = [score(p)-score(q) for p, q in pairs]
print("matched pass wins/ties/losses:", sum(d > 0 for d in diff),
      diff.count(0), sum(d < 0 for d in diff))
print("first surviving s histogram:", sorted(Counter(v[0] for v in witnesses.values()).items()))

if passed:
    p = min(passed, key=lambda t: (-score(t), t))
    # Independent check on this example using the explicit Legendre coefficients:
    # 2^r Q_r(c) = sum_j (-1)^j C(r,j) C(2r-2j,r) c^(floor(r/2)-j).
    fact = [1]*p
    for i in range(1, p):
        fact[i] = fact[i-1]*i % p
    ifact = [1]*p
    ifact[-1] = pow(fact[-1], -1, p)
    for i in range(p-1, 0, -1):
        ifact[i-1] = ifact[i]*i % p
    def choose(a, b):
        return fact[a]*ifact[b]*ifact[a-b] % p
    for s, r in rows[p].items():
        if r:
            c, value = -s*s % p, 0
            for j in range(r//2+1):
                term = choose(r, j)*choose(2*r-2*j, r)
                value = (c*value + (-term if j & 1 else term)) % p
            assert value == 0
    print("most held-out hits (tie: smallest prime):", p,
          "first rows for s=1..20 (0=survives):", [rows[p][s] for s in range(1, 21)],
          "survivor (s,c,product):", witnesses.get(p))
if witnesses:
    p = max(witnesses, key=lambda t: (witnesses[t][0], t))
    print("latest first survivor (tie: largest prime), p,s,c,product:", p, *witnesses[p])
```
