```python
from pathlib import Path
src = r'''
from functools import cache
from itertools import combinations
from collections import defaultdict, Counter
import sympy as s

y = s.symbols('y')
one = s.Poly(1, y, domain=s.ZZ)
Y = s.Poly(y, y, domain=s.ZZ)

# A rooted tree is the sorted tuple of its rooted child trees.
levels = {1: [()]}
for h in range(2, 11):
    options = [(j, t) for j in range(1, h) for t in levels[j]]
    def multisets(rem, start):
        if not rem:
            yield ()
        else:
            for i in range(start, len(options)):
                j, t = options[i]
                if j > rem:
                    break
                for rest in multisets(rem-j, i):
                    yield (t,) + rest
    levels[h] = sorted(tuple(sorted(t)) for t in multisets(h-1, 0))

@cache
def order(t):
    return 1 + sum(map(order, t))

@cache
def BE(t):
    # At x=z+1/z and y=z², B=z^h P(x), E=z^(h-1) D(x).
    e, correction = one, 0*one
    for u in t:
        b0, e0 = BE(u)
        correction = correction*b0 + e*e0
        e = e*b0
    return (one+Y)*e - Y*correction, e

@cache
def inside(f):
    ans = []
    for (a,b), mult in f.intervals(eps=s.Rational(1, 2**35)):
        if 0 < a <= b < 1:
            ans.append((a,b))
        else:
            assert b <= 0 or a >= 1 or a == b
    return ans

@cache
def perron_key(t):
    b,e = BE(t)
    f = b-Y*e
    roots = sorted((a,b0,fac,j) for fac,m in f.factor_list()[1]
                   for j,(a,b0) in enumerate(inside(fac)))
    if not roots:
        return None
    a,b0,fac,j = roots[0]  # x(z) decreases: smallest z gives largest energy.
    assert len(roots) == 1 or b0 < roots[1][0]
    assert f.gcd(f.diff()).rem(fac) != 0
    return fac,j

heads = [t for h in range(5,11) for t in levels[h] if len(t) >= 2]
buckets = defaultdict(list)
for t in heads:
    key = perron_key(t)
    if key is not None:
        buckets[key].append(t)
pairs = [(a,b,key) for key,ts in buckets.items() for a,b in combinations(ts,2)
         if order(a) != order(b)]
def code(t):
    return '(' + ''.join(map(code,t)) + ')'
'''
exec(src)
Path("halfline_match_catalog.py").write_text(src)
print("Orders 5..10, root degree >=2; eligible counts:",
      sorted(Counter(order(t) for ts in buckets.values() for t in ts).items()))
print("Heads, eligible, distinct energies, unequal-order matching pairs:",
      len(heads), sum(map(len,buckets.values())), len(buckets), len(pairs))
for i,(a,b,(f,j)) in enumerate(pairs,1):
    print(i, order(a), order(b), code(a), code(b), "z0²:", f.as_expr(),
          "isolator:", inside(f)[j])
```
