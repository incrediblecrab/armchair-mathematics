```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import prod, comb
from importlib.util import find_spec

def coeffs(m):
    a = [1]
    for _ in range(m):
        a = [sum(a[i-j] for j in range(3) if 0 <= i-j < len(a))
             for i in range(len(a)+2)]
    return a

R, B = coeffs(21), coeffs(4)
classes = []
for c in combinations_with_replacement(product(range(3), range(9)), 3):
    q = sum(a+b for a,b in c)
    if 0 <= 66-3*q <= 42:
        w = len(set(permutations(c))) * prod(B[b] for a,b in c) * R[66-3*q]
        classes.append((c,q,w))

# A d-factor of the residual graph supplies the non-triple part of a witness.
# Bound the minimum number of copies one must delete from 2K7 to destroy it.
# Tutte's obstruction has slack <= (number of odd components)-2 by parity.
@lru_cache(None)
def resilience(d):
    assert tuple(sorted(d)) == d and sum(d)%2 == 0
    best = 43
    for t in range(8):
        for s in range(8-t):
            r = 7-s-t
            # Minimum slack before deletions: largest demands in T, smallest in S.
            slack = sum(d[:s]) - (sum(d[7-t:]) if t else 0) + 4*comb(t,2) + 2*t*r
            for k in (range(1,r+1) if r else [0]):
                # To obtain k components, all edges between the components vanish.
                cross = 2*((r-k+1)*(k-1)+comb(k,2)) if k else 0
                need = max(0, slack-k+2)
                double = min(need//2, 2*comb(t,2))
                rest = need-2*double
                if rest <= 2*t*r:
                    cost = double+rest
                elif need <= 4*comb(t,2)+2*t*r:
                    cost = (need+1)//2 if need <= 4*comb(t,2) else 2*comb(t,2)+need-4*comb(t,2)
                else:
                    continue
                # Odd need can sometimes be covered by one extra double deletion.
                if need <= 4*comb(t,2):
                    cost = (need+1)//2
                best = min(best, cross+cost)
    return best

# For each deletion budget list residual length and the high degrees/3
# modulo 3 of universally feasible demands. Relabeling is always allowed.
safe = defaultdict(set)
for d in combinations_with_replacement(range(0,13,3),7):
    if sum(d)%6 or sum(d)>72:
        continue
    threshold = resilience(d)
    if not threshold:
        continue
    for h in set(permutations(d,3)):
        for q in range(8,18):
            if 3*q-24 < threshold:
                safe[q].add((sum(d)//6, tuple((v//3)%3 for v in h)))

def succeeds(c, profiles):
    for y in product(*(range(a+1) for a,b in c)):
        sy = sum(y)
        for rem,h in profiles:
            # 3*rem residual edges; remaining edges come as whole triples.
            z = tuple((y[i]-sy-h[i])%3 for i in range(3))
            if any(u>b for u,(a,b) in zip(z,c)):
                continue
            left = 12-rem-sy-sum(z)
            if left >= 0 and left%3 == 0 and left//3 <= sum((b-u)//3 for u,(a,b) in zip(z,c)):
                return True
    return False

whole = {(0,(0,0,0))}
out = defaultdict(lambda: [0,0,0,0])
for c,q,w in classes:
    if succeeds(c,whole):
        continue
    j = 0 if succeeds(c,safe[q]) else 2
    out[q][j] += 1
    out[q][j+1] += w
print("q: classes/tables newly certified; classes/tables still open")
for q,v in sorted(out.items()):
    print(q,*v)
print("totals",*[sum(v[i] for v in out.values()) for i in range(4)])
print("available exact solver interfaces:",
      [m for m in ['pysat','z3','ortools','dd','islpy'] if find_spec(m)])
```
