```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb

P = (0,7,1,6,2,5,3,4)
Q = tuple(7-i for i in P)
T = [tuple((i+j)%7 for j in range(3)) for i in range(7)]

def red(x,y):
    return (x-y)%7 in (0,1,6)

def path_on(s,p):
    return all(red(s[a],s[b]) for a,b in zip(p,p[1:]))

@cache
def local_ok(s):
    return not any(path_on(v,P) or path_on(v,Q) for v in combinations(s,8))

def halves(c,a,b):
    # After removing the two internal c's, the interior is exactly aaabbb.
    for i,j in combinations(range(1,9),2):
        other = iter((a,)*3+(b,)*3)
        yield tuple(c if k in (0,i,j,9) else next(other) for k in range(10))

def digits(w):
    return ''.join(map(str,w))

mate = lambda w: tuple((4-x)%7 for x in w)
hist = Counter()
for u in halves(0,6,1):
    for v in halves(4,3,5):
        w = u+(2,)*4+v
        for t in T:
            if not local_ok(tuple(x for x in w if x in t)):
                hist[t[0]] += 1
                break
        else:
            hist["pass"] += 1
            candidate = w
print("first failing local triple, indexed by start 0..6, then pass:",
      [hist[i] for i in range(7)] + [hist["pass"]])
assert hist["pass"] == 1
print("words passing every local test:", digits(candidate), digits(mate(candidate)))
for w in (candidate,mate(candidate)):
    masks = Counter()
    witnesses = {}
    for I in combinations(range(24),8):
        s = tuple(w[i] for i in I)
        h = int(path_on(s,P)) + 2*int(path_on(s,Q))
        masks[h] += 1
        if h and h not in witnesses:
            witnesses[h] = (I,digits(s))
    blue = sum(not any((red(a,b),red(b,c),red(c,d),red(d,a)))
               for a,b,c,d in combinations(w,4))
    assert sum(masks.values()) == comb(24,8)
    print(digits(w), "eight-sets [neither,ordinary only,reflected only,both]:",
          [masks[i] for i in range(4)], "blue perimeters:", blue, "of", comb(24,4))
    print("first violating zero-based indices and their increasing class words:", witnesses)
```
