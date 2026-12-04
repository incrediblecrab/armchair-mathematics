```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt

def square(x):
    return x >= 0 and isqrt(x)**2 == x

N = 70
divs = {g: [h for h in range(1, 2*g+1) if 2*g % h == 0]
        for g in range(1, 18)}
prod = {(g, h): {a*b for a in divs[g] for b in divs[h]}
        for g in divs for h in divs}
names = ("quadratic", "positive-root cross-ratio",
         "primitive q=8P, P odd", "actual block cancellation")
counts = Counter()
seeds = {name: {} for name in names}
control = None

def record(stage, L, D, w):
    name = names[stage]
    counts[name] += 1
    if (L, D) not in seeds[name] or w < seeds[name][L, D]:
        seeds[name][L, D] = w

for i, j, k in combinations(range(1, 18), 3):
    ratios = {F(u, v) for u in prod[i, k-j] for v in prod[j, k-i] if u < v}
    for c in ratios:
        p, r = c.as_integer_ratio()
        A = k*p*p + (r-p)*p*i
        H = k*r*p
        C = k*r*r - (r-p)*r*j
        delta = H*H - A*C
        if not square(delta):
            continue
        d = isqrt(delta)
        for t in {H-d, H+d}:
            T = F(t, A)
            if not (T > 1 and j > i*T and i*T*T > j):
                continue
            z = (i*T*T-j)/(2*(j-i*T))
            L, D = ((2*z+1)/(i*z*z)).as_integer_ratio()
            w = (k, i, j, c, T)
            record(0, L, D, w)
            terms = [D*D + n*L*D for n in (0, i, j, k)]
            assert all(map(square, terms))
            x, y, v, b = map(isqrt, terms)
            if F((y-x)*(b-v), (v-x)*(b-y)) != c:
                continue
            record(1, L, D, w)
            # In a primitive progression the reduced slope q/x0^2
            # already has numerator q and denominator x0^2.
            if not square(D) or L % 16 != 8:
                continue
            record(2, L, D, w)
            x, y, v, b = (isqrt(D+n*L) for n in (0, i, j, k))
            P = L//8
            diffs = (y-x, b-v, v-x, b-y)
            gaps = (i, k-j, j, k-i)
            blocks = tuple(gcd(e, P) for e in diffs)
            hs = tuple(e//(2*a) for e, a in zip(diffs, blocks))
            assert all(2*a*h == e and 2*g % h == 0
                       for e, a, h, g in zip(diffs, blocks, hs, gaps))
            if blocks[0]*blocks[1] != blocks[2]*blocks[3]:
                continue
            assert F(hs[0]*hs[1], hs[2]*hs[3]) == c
            record(3, L, D, w)
            if (i, j, k, c, T) == (2, 5, 7, F(1, 5), F(5, 3)):
                control = (L, D, (x, y, v, b), blocks, hs)

print("control (L,D,roots,A,h):", control)
assert control is not None
for name in names:
    hist = Counter()
    tie_progressions = defaultdict(set)
    winning = []
    for (L, D), (k, i, j, c, T) in seeds[name].items():
        lo = k-69
        prefix = [0]
        for n in range(lo, 70):
            prefix.append(prefix[-1] + square(D*D+n*L*D))
        for s in range(lo, 1):
            m = prefix[s-lo+70] - prefix[s-lo]
            hist[m] += 1
            if m >= 13:
                a, q = D*D+s*L*D, L*D
                if square(D):
                    a, q = a//D, q//D
                if m > 13:
                    winning.append((a, q, m))
                else:
                    tie_progressions[q].add(a)
    print(name, "seeds/slopes/windows/max/tie windows:",
          counts[name], len(seeds[name]), sum(hist.values()), max(hist), hist[13])
    print("  maximizing a by q:", {q: sorted(aa) for q, aa in sorted(tie_progressions.items())})
    print("  wins:", winning)
    if name == names[-1]:
        print("  window histogram:", sorted(hist.items()))
        for q, aa in sorted(tie_progressions.items()):
            a = min(aa, key=lambda a: (abs(a), a))
            hits = [(n, isqrt(a+n*q)) for n in range(70) if square(a+n*q)]
            print("  representative (q,a,index-root pairs):", q, a, hits)
```
