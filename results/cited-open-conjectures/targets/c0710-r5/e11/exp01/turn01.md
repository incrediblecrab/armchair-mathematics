```python
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from sympy import factorint

W = 56
pairs = [(k, l, k*l) for k in range(1, W+1) for l in range(1, W//k+1)]
min9 = prod([2, 3, 5, 7, 11, 13, 17, 19, 23])

@lru_cache(None)
def factors(n):
    return tuple((int(p), int(e)) for p, e in factorint(n).items())

Rlist = [r for r in range(2, W+1) if len(factors(r)) == 1]
windows = set()
total = Counter()

def scan(R):
    s = Counter()

    @lru_cache(None)
    def groups(n):
        # Group divisors by omega, admitting only full powers >= R
        # and no prime in common with R.
        out = [[1]]
        for p, e in factors(n):
            if R % p == 0:
                continue
            powers = [p**j for j in range(1, e+1) if p**j >= R]
            if powers:
                out.append([])
                for j in range(len(out)-2, -1, -1):
                    out[j+1].extend(d*b for d in out[j] for b in powers)
        return out

    def reconstruct(k1, l1, g1, k2, l2, g2, P, C, H, branch):
        s[branch + "_equations"] += 1
        M = R*P*C
        c = 1 if M % 2 else 2
        q = c*c*M
        x1, y1 = R*k1*P, l1*C
        x2, y2 = k2*P, R*l2*C
        if c*(x1+y1) % 2 or c*(x2+y2) % 2:
            return
        u1, v1 = c*abs(x1-y1)//2, c*(x1+y1)//2
        u2, v2 = c*abs(x2-y2)//2, c*(x2+y2)//2
        assert v1*v1-u1*u1 == q*g1 and v2*v2-u2*u2 == q*g2
        assert u2*u2-u1*u1 == q*H
        if gcd(u1, q) != 1 or (u1, v1) == (u2, v2):
            return
        s[branch + "_primitive"] += 1
        lo, hi = max(g1, H+g2)-W, min(0, H)
        assert lo <= hi
        for t in range(lo, hi+1):
            windows.add((q, u1*u1+t*q))

    for k1, l1, g1 in pairs:
        for k2, l2, g2 in pairs:
            A = k2*k2-(R*k1)**2
            D = (R*l2)**2-l1*l1
            if A == 0 and D == 0:
                s["identical_coefficients"] += 1
                continue
            if A == 0 or D == 0:
                s["one_zero"] += 1
                for H in range(g1-W, W-g2+1):
                    B = 2*R*(g2-g1+2*H)
                    # P/C = D/B if A=0, or B/A if D=0.
                    top, bot = (D, B) if A == 0 else (B, A)
                    if top*bot <= 0:
                        continue
                    d = gcd(top, bot)
                    P, C = abs(top)//d, abs(bot)//d
                    if R*P*C < min9 or gcd(R, P*C) != 1:
                        continue
                    f = factors(P) + factors(C)
                    if len(f) != 8 or any(p**e < R for p, e in f):
                        continue
                    assert A*P*P-B*P*C+D*C*C == 0
                    reconstruct(k1,l1,g1,k2,l2,g2,P,C,H,"one_zero")
                continue

            s["nonzero"] += 1
            if R*abs(A*D) < min9:
                continue
            GC, GP = groups(abs(A)), groups(abs(D))
            for j in range(max(0, 9-len(GP)), min(8, len(GC)-1)+1):
                for C in GC[j]:
                    for P in GP[8-j]:
                        if gcd(P, C) != 1:
                            continue
                        s["nonzero_divisor_choices"] += 1
                        M = R*P*C
                        H, rem = divmod(A*P*P+D*C*C-2*M*(g2-g1), 4*M)
                        if rem == 0 and g1-W <= H <= W-g2:
                            reconstruct(k1,l1,g1,k2,l2,g2,P,C,H,"nonzero")
    assert s["nonzero"] + s["one_zero"] + s["identical_coefficients"] == len(pairs)**2
    groups.cache_clear()
    return s

for R in Rlist:
    total.update(scan(R))

def hits(q, a):
    return tuple(i for i in range(W+1)
                 if (n := a+i*q) >= 0 and isqrt(n)**2 == n)

hist = Counter()
best = None
for q, a in sorted(windows):
    ix = hits(q, a)
    hist[len(ix)] += 1
    if best is None or len(ix) > len(best[2]):
        best = (q, a, ix)

print("R:", Rlist, "ordered coefficient pairs per endpoint pair:", len(pairs))
print("opposite-side reconstruction totals:", dict(sorted(total.items())))
print("distinct feasible primitive windows:", len(windows), "hit histogram:", sorted(hist.items()))
print("best reconstructed (q,a,indices):", best)
print("benchmark indices:", hits(24, 1))
# Independently bound same-full-split repetitions: C|A, P|D when
# both are nonzero. If one vanishes, its divisor bound is replaced
# by |2(g2-g1+2H)| <= 2*(2W-2); both zero means identical pairs.
same_bound = max(W*W-1, 2*(2*W-2))**2
print("same-full-split upper bound on q/c^2:", same_bound, "nine-prime minimum:", min9)
```
