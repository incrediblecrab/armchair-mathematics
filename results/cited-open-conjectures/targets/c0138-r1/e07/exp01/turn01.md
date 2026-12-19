```python
from math import gcd, prod
from collections import Counter, defaultdict
from fractions import Fraction
from sympy import primerange, integer_nthroot

Q = 10**8
primes = list(primerange(2, 125001))
Ds = [d for d in range(-64, 65) if d and d % 32]
counts = defaultdict(Counter)
denoms = defaultdict(set)
max_denoms = defaultdict(set)
best = {}
controls = set()
wins = set()
small_recons = set()

def lifted_roots(ell, D, exponents):
    targets = {5*e: ell**e for e in exponents}
    rs = [r for r in range(ell) if (r**5-D) % ell == 0]
    mod = ell
    for n in range(1, max(targets)+1):
        if not rs:
            break
        if n in targets:
            for r in rs:
                assert 0 < r < mod and pow(r, 5, mod) == D % mod
                yield targets[n], r
        if n == max(targets):
            break
        nxt = []
        for r in rs:
            h = ((D-r**5)//mod) % ell
            slope = (5*r**4) % ell
            if slope:
                nxt.append(r + mod*((h*pow(slope, -1, ell)) % ell))
            elif h == 0:
                nxt.extend(r + mod*i for i in range(ell))
        rs, mod = nxt, mod*ell

def positive_reconstructions(r, N):
    # Euclidean remainders give |ru-jN|, starting with j/u = 0/1.
    A, B, v, u, positive = N, r, 0, 1, True
    while B:
        if positive:
            yield B, u
        h, rem = divmod(A, B)
        A, B, v, u, positive = B, rem, u, v+h*u, not positive

def fifth_divisors(C, cap, ps, primorial):
    # After five gcds, g is exactly the product of primes t with t^5 | C.
    g, v = gcd(C, primorial), C
    for _ in range(4):
        if g == 1:
            return [1]
        v //= g
        g = gcd(g, v)
    if g == 1:
        return [1]
    result = [1]
    for t in ps:
        if t > cap or g == 1:
            break
        if g % t:
            continue
        g //= t
        z, step, power = C, t**5, t
        extra = []
        while power <= cap and z % step == 0:
            extra.extend(b*power for b in result if b*power <= cap)
            power *= t
            z //= step
        result += extra
    return result

fifth31 = {pow(i, 5, 31) for i in range(31)}
def is_fifth(T):
    return T % 11 in (0, 1, 10) and T % 31 in fifth31 and integer_nthroot(T, 5)[1]

def record(key, p, q, k, d, D, u, L, M, P):
    counts[key]["certified_presentations_with_multiplicity"] += 1
    denoms[key].add(q)
    n, b = M*M, P**3
    if key not in best or n*best[key][1] > b*best[key][0]:
        best[key] = (n, b, (p, q, k, d, D, u, L))
    if n > b:
        obj = (5, k, p, q, d)
        if obj not in wins:
            mid = k*(2*q*q)**5
            assert gcd(p, k*q) == 1 and not integer_nthroot(k, 5)[1]
            assert p**5-k*q**5 == d and (2*p*q-1)**5 < mid < (2*p*q+1)**5
            print("WIN", obj, "M,P,M²-P³", M, P, n-b,
                  "strict convergence margins", mid-(2*p*q-1)**5, (2*p*q+1)**5-mid)
            wins.add(obj)

def scan(mode, ell, exponents, defects):
    opts = {}
    for e in exponents:
        L = ell**e
        maxm = Q//L if mode == "box" else L*L
        bound = maxm if mode == "box" else min(maxm, 997)
        ps = [t for t in primes if t <= bound and (mode == "box" or t != 3)]
        opts[L] = (maxm, ps, prod(ps))
        counts[mode]["prime_powers"] += 1
    K = 5001 if mode == "box" else 2
    for D in defects:
        for L, r in lifted_roots(ell, D, exponents):
            N = L**5
            maxm, ps, primorial = opts[L]
            counts[mode]["roots"] += 1
            if ell == 5:
                counts[mode]["roots_at_5"] += 1
            for p, u in positive_reconstructions(r, N):
                counts[mode]["positive_CF_reconstructions"] += 1
                if gcd(p, D) != 1 or gcd(p, u) != 1:
                    continue
                d = D*u**5
                A = p**5
                T = A-d
                if T < K*N:
                    continue
                C, rem = divmod(T, N)
                assert rem == 0
                if is_fifth(T):
                    continue
                small = p <= 10**12 and u <= 135
                if mode == "box" and small:
                    small_recons.add((L, D, p, u))
                cap = maxm if C >= K*maxm**5 else int(integer_nthroot(C//K, 5)[0])
                admissible = []
                for m in fifth_divisors(C, cap, ps, primorial):
                    q = L*m
                    k, rem = divmod(C, m**5)
                    assert rem == 0 and k >= K
                    control = (p, q, k, d) == (23, 9, 109, 2)
                    if not control and (q <= 3000 or (q <= 10**7 and k <= 5000)):
                        continue
                    cofactor = m
                    while cofactor % ell == 0:
                        cofactor //= ell
                    mixed = cofactor != 1
                    if not control and ell == 3 and not mixed and d == 2:
                        continue
                    U = 2*p*q
                    mid = T*(2*q)**5
                    if not (U-1)**5 < mid < (U+1)**5:
                        continue
                    M, P = min(A, T), abs(d)*p*k*q
                    if control:
                        assert Fraction(M*M, P**3) == Fraction(4782969, 10609624)
                        controls.add((D, L, r, u, M, P))
                        continue
                    keys = [mode, mode+("/mixed" if mixed else "/pure")]
                    if mode == "box" and small:
                        keys.append("box/small")
                    if mode == "box" and abs(D) not in (2, 3, 7, 11):
                        keys.append("box/other_D")
                    if mixed and u > 1:
                        keys.append(mode+"/mixed_u_gt_1")
                    for key in keys:
                        record(key, p, q, k, d, D, u, L, M, P)
                    admissible.append(q)
                if admissible:
                    max_denoms[mode].add(max(admissible))

for ell in primerange(2, 98):
    e, L, exps = 1, ell, []
    while L <= Q:
        if L >= 800:
            exps.append(e)
        e, L = e+1, L*ell
    if exps:
        scan("box", ell, exps, Ds)

scan("3adic", 3, list(range(1, 129)), [-2, 2])
assert controls
print("CONTROL (D,L,r,u,M,P)", sorted(controls))
print("Distinct winning-box-size reconstructions before finding m:", len(small_recons))
for mode in ("box", "3adic"):
    print(mode, dict(counts[mode]), "distinct largest admissible q", len(max_denoms[mode]))
for key in sorted(denoms):
    qs = sorted(denoms[key])
    n, b, obj = best[key]
    print(key, "distinct q", len(qs), "smallest", qs[:8], "largest", qs[-1],
          "best (p,q,k,d,D,u,L)", obj, "R", Fraction(n, b))
print("union of mixed denominators", len(denoms["box/mixed"] | denoms["3adic/mixed"]),
      "distinct wins", len(wins))
```
