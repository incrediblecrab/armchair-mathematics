```python
from functools import cache
from itertools import combinations
from collections import Counter

n = 29
full = (1 << n) - 1
B = sum(1 << x for x in (0, 1, 4, 6))

@cache
def shifts(b):
    return tuple(((b << t) | (b >> (n-t))) & full for t in range(n))

@cache
def trade(b, u):
    gain = (1 << (n-u.bit_count())) - (1 << (n-(u|b).bit_count()))
    if not gain:
        return 0, 0
    needs = sorted({t & ~b for t in shifts(b) if t & u == t}, key=int.bit_count)
    terms = {0: 1}
    done = []
    for e in needs:
        if any(f & e == f for f in done):
            continue
        done.append(e)
        after = terms.copy()
        for x, v in terms.items():
            y = x | e
            after[y] = after.get(y, 0) - v
        terms = {x:v for x,v in after.items() if v}
    loss = sum(v * (1 << (n-b.bit_count()-x.bit_count())) for x,v in terms.items())
    return gain, loss

def join(xs):
    a = 0
    for x in xs:
        a |= x
    return a

# Independently verify the three ratio minimizers and the starting best
# singleton by literal enumeration of every relevant principal trace.
b8 = B | shifts(B)[7]
for b, q, expected in [
    (B, (28,6,13,20), (6144,22579200)),
    (B, (3,4,7,9), (458752,23396352)),
    (B, (5,6,7,8), (458752,23396352)),
    (b8, (16,18,19,23), (3968,1992064)),
]:
    u = join(shifts(b)[i] for i in q)
    active = u & ~b
    x = active
    failures = 0
    contained = [(i,t) for i,t in enumerate(shifts(b)) if t & u == t]
    while True:
        failures += not any((x|b) & t == t for _,t in contained)
        if not x:
            break
        x = (x-1) & active
    ell = failures << (n-(b|u).bit_count())
    assert trade(b,u) == expected and ell == expected[1]
    print("trace audit:", b.bit_count(), q, "witness shifts", [i for i,_ in contained],
          "failed traces / free-coordinate multiplier", failures, 1 << (n-(b|u).bit_count()))

# Remove any ambiguity about admissibility: test even four-pair tuples with
# repeated shift positions. A code selecting U equal to a single translate
# cannot win: U itself is a member, so every member must contain U.
T = shifts(B)
onecopy = set(T)
census = Counter()
unresolved = []
max_slack = None
for u in range(n):
    for v in range(n):
        pos = [(j*u+b*v) % n for j in range(4) for b in range(2)]
        if len(set(pos)) == 8:
            census["eight distinct, covered in run 1"] += n
            continue
        for r in range(n):
            p = [T[(r+i) % n] for i in pos]
            words = [join(p[2*j+((a >> j)&1)] for j in range(4)) for a in range(16)]
            candidate = {x:trade(B,x) for x in set(words) if x not in onecopy}
            candidate = {x:z for x,z in candidate.items() if z[0]}
            if not candidate:
                census["only single-copy or zero-gain generators"] += 1
                continue
            if all(ell > 8*g for g,ell in candidate.values()):
                census["all other generators have loss > 8 gain"] += 1
                continue
            # At the largest singleton loss L of a purported winning code,
            # bound total gain both by distinct filters and by complementary pairs.
            worst = None
            for L in sorted({ell for g,ell in candidate.values()}):
                allowed = {x:g for x,(g,ell) in candidate.items() if ell <= L}
                ub = min(sum(allowed.values()),
                         sum(max(allowed.get(words[i],0), allowed.get(words[15-i],0))
                             for i in range(8)))
                worst = max(worst or (-(1 << 60),0,0), (ub-L,ub,L))
            max_slack = max(max_slack or (-(1 << 60),), (*worst,r,u,v))
            if worst[0] > 0:
                unresolved.append((r,u,v,worst))
            else:
                census["largest-singleton-loss bound rules out gain"] += 1
print("all ordered four-pair parameter tuples:", dict(census), "unresolved", len(unresolved),
      unresolved[:8], "largest (gain upper bound - L, bound, L, r,u,v) in threshold test", max_slack)
assert sum(census.values()) + len(unresolved) == n**3
pairs = [(i,(i+h)%n) for i in range(n) for h in (1,7)]
print("unordered triples of disjoint gap-1/7 shift pairs per B:",
      sum(len(set(p+q+r)) == 6 for p,q,r in combinations(pairs,3)))
```
