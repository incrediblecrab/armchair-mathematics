```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb

n, a, h = 8195, 4085, 4097
v = {k: (-1)**k * comb(n, k) for k in range(a, h+1)}
c = {k: k*(n-k) for k in v}

def words(lo, hi):
    for d in product((0, 1, -1), repeat=hi-lo):
        x = sum(t*v[k] for k, t in enumerate(d, lo))
        y = sum(t*v[k]*c[k] for k, t in enumerate(d, lo))
        yield x, y, d

# The previous cuts forced every digit below a to zero. Test the remaining
# 3^13 assignments in both orientations against the original integer rows.
mid = 4091
left = list(words(a, mid))
right = list(words(mid, h+1))
first = Counter(x for x, y, d in left)
both = defaultdict(list)
for x, y, d in left:
    both[x, y].append(d)
first_count = sum(first[-x] for x, y, d in right)
solutions = [e+d for x, y, d in right for e in both.get((-x,-y), ())]
print("tail [4085,4097], exact join sizes and Cartesian product:",
      len(left), len(right), len(left)*len(right))
print("exact zeroth-row solutions:", first_count)
print("exact two-row solutions (both orientations):", solutions)

# Reconstruct the previously reported three oriented prefixes at p=4099,
# then give a compact exact certificate for each of their final-trit choices.
p = 4099
assert n-p == h-1 and v[h] % p == 0
res = defaultdict(list)
for x, y, d in left:
    res[x%p, y%p].append(d)

def oriented(d):
    return next((t for t in d if t), 1) == 1

prefixes = [e+d for x, y, d in words(mid, h)
            for e in res.get((-x%p, -y%p), ()) if oriented(e+d)]
print("oriented prefixes passing p=4099:", len(prefixes))
B = abs(v[h])
for pre in sorted(prefixes):
    support = [(k,t) for k,t in enumerate(pre,a) if t]
    cert = []
    for t in (0,1,-1):
        d = pre+(t,)
        if not oriented(d):
            continue
        x = sum(u*v[k] for k,u in enumerate(d,a))
        y = sum(u*v[k]*c[k] for k,u in enumerate(d,a))
        cert.append((t, str(Fraction(x,B)), str(Fraction(y,B)) if not x else "not needed"))
    print("prefix support:", support, "(last trit, M0/B, second row/B if needed):", cert)
assert sorted(d for d in solutions if oriented(d)) == sorted(
    pre+(t,) for pre in prefixes for t in (0,1,-1)
    if oriented(pre+(t,)) and
    all(sum(u*v[k]*factor(k) for k,u in enumerate(pre+(t,),a)) == 0
        for factor in (lambda k: 1, c.__getitem__)))
```
