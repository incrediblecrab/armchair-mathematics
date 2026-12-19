```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter

P = tuple(product(range(3), repeat=2))
A, B = (1, 0), (0, 1)
ranks = (7, 10, 16, 19)

# Derive the local choices directly from the two indexed pairs of copies.
opts = {}
for c in range(3):
    local = []
    for a,b in product(range(3), repeat=2):
        if (a-b+c) % 3 == 0:
            z = a+b-2
            assert (b - (1-z-c)) % 3 == 0
            local.append(z)
    d = 2 if c == 0 else 1
    assert sorted(local) == [-d, 0, d]
    opts[d] = tuple(sorted(local))

@lru_cache(None)
def half(rows):
    states = {(0,0,0): 0}
    for x,y,d in rows:
        nxt = {}
        for (s,i,j),cost in states.items():
            for z in opts[d]:
                key = (s+z, (i+z*x)%3, (j+z*y)%3)
                nxt[key] = min(nxt.get(key, 99), cost + (z != 0))
        states = nxt
    return states

def distance(rows):
    m = len(rows)//2
    left, right = half(rows[:m]), half(rows[m:])
    return min((v + right[(1-s, -x%3, -y%3)]
                for (s,x,y),v in left.items() if (1-s,-x%3,-y%3) in right),
               default=99)

def same_line(p,q,h):
    return ((p[0]-q[0])*h[1] - (p[1]-q[1])*h[0]) % 3 == 0

# A stronger finite check: discard triples at identical centered points,
# keeping both pivot rows. This preserves the centered equations; any
# repair on this core extends by delta=0, without any requirement that
# the core itself define a valid deformation.
summary = Counter()
failed = []
for h in (A, B, (1,1), (1,2)):  # all four possible marker directions
    for k in range(8):
        for extra in combinations([p for p in P if p not in (A,B)], k):
            pts = (A,B) + extra
            linesizes = [sum(same_line(p,q,h) for q in pts) for p in pts]
            if linesizes[:2] != [1,1] or max(linesizes) > 2:
                continue  # a marked two-row repair is already guaranteed
            for ns in product((1,2,3), repeat=len(pts)):
                n = sum(ns)
                if not any(r >= n and (r-n)%3 == 0 for r in ranks):
                    continue
                if any(sum(m*p[j] for m,p in zip(ns,pts))%3 for j in (0,1)):
                    continue
                best = 99
                for da,db in ((1,1),(1,2),(2,1)):
                    choices = []
                    for i,m in enumerate(ns):
                        # Number of d=1 rows at each point. Both points
                        # of a two-point h-coset must be inactive.
                        if linesizes[i] == 2:
                            choices.append((0,))
                        elif i < 2:
                            d = (da,db)[i]
                            choices.append(range(int(d==1), m+1-int(d==2)))
                        else:
                            choices.append(range(m+1))
                    worst = 0
                    for ones in product(*choices):
                        rows = tuple((x,y,d) for (x,y),m,j in zip(pts,ns,ones)
                                     for d in (1,)*j + (2,)*(m-j))
                        worst = max(worst, distance(rows))
                        if worst == 99:
                            break
                    best = min(best, worst)
                summary[n,best] += 1
                if best == 99:
                    failed.append((h,pts,ns))
print("Counts by (core size, guaranteed number of nonzero deltas):")
for key,count in sorted(summary.items()):
    print(key, count)
print("Failed cores:", failed)
```
