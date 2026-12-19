```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, isqrt
from bisect import bisect_right
import json

work = Path(mkdtemp(prefix="reciprocal57_"))
L = 56

# Anchor one pair at (0,j). A second pair (k,l) forces h=kl/(k+l-j).
# Store h=H/D and d=R/D, with D>0.
groups = defaultdict(list)
for j in range(1, L + 1):
    for k, l in combinations((i for i in range(1, L + 1) if i != j), 2):
        D, H = k + l - j, k*l
        if not D:
            continue
        if D < 0:
            D, H = -D, -H
        g = gcd(H, D)
        H, D = H//g, D//g
        n = H*(H-j*D)
        if n <= 0:
            continue
        R = isqrt(n)
        if R*R == n:
            groups[j,H,D,R].append((k,l))

seeds = defaultdict(set)
for (j,H,D,R), pairs in groups.items():
    for p,r in combinations(pairs, 2):
        s = tuple(sorted((0,j,*p,*r)))
        assert len(set(s)) == 6
        if gcd(*s) != 1 or s > tuple(s[-1]-x for x in reversed(s)):
            continue
        assert all((D*x-H)*(D*y-H) == R*R for x,y in ((0,j),p,r))
        seeds[s].add((H,D,R))

example = (0,1,2,11,17,35)
assert (-1,1,6) in seeds[example]
assert [i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i] == [
    0,1,2,5,7,12,15,22,26,35,40,51]

# Positive realizations of proper subsets are useful controls. These bounds
# affect witness discovery only; a missing witness is never an exclusion.
qmax, xmax = 4096, 1024
witness = {}
def norm(s):
    v = tuple(i-s[0] for i in s)
    g = gcd(*v)
    return tuple(i//g for i in v)

for q in range(1, qmax+1):
    classes = defaultdict(list)
    for x in range(xmax+1):
        if gcd(x,q) == 1:
            classes[x*x % q].append(x*x)
    for ys in classes.values():
        for b in range(len(ys)-4):
            a = ys[b]
            if ys[b+4]-a > q*L:
                continue
            end = bisect_right(ys, a+L*q, lo=b+5)
            offsets = [(y-a)//q for y in ys[b+1:end]]
            for v in combinations(offsets,4):
                g = gcd(*v)
                key = (0,*(i//g for i in v))
                if key not in witness:
                    witness[key] = (q*g,a)

for s,(q,a) in witness.items():
    assert q > 0 and all(isqrt(a+q*i)**2 == a+q*i for i in s)

def witnessed(s):
    return sum(norm(v) in witness for v in combinations(s,5))
def rev(s):
    return tuple(s[-1]-i for i in reversed(s))

asym = [s for s in seeds if s != rev(s)]
score = {s:max(witnessed(s),witnessed(rev(s))) for s in asym}
ranked = sorted(asym, key=lambda s:(-score[s],s[-1],s))
(work/"seeds.json").write_text(json.dumps([[s,sorted(ps)] for s,ps in sorted(seeds.items())]))
(work/"five_witness.json").write_text(json.dumps([[s,*v] for s,v in sorted(witness.items())]))
print("work directory:",work)
print("primitive six-shapes modulo translation and reflection:",len(seeds))
print("distinct (shape,h,d) triples:",sum(map(len,seeds.values())))
print("asymmetric shapes:",len(asym))
print("oriented five-shapes with verified positive-difference witnesses:",len(witness))
print("asymmetric shape histogram by number of witnessed five-subsets in better orientation:",
      sorted(Counter(score.values()).items()))
print("priority controls (not yet a survivor count or an exclusion):")
for s in ranked[:15]:
    print(s, sorted(seeds[s]), witnessed(s), witnessed(rev(s)))
print("specified example:", example, sorted(seeds[example]), witnessed(example), witnessed(rev(example)))
```
