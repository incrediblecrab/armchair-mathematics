```python
from itertools import product
from math import comb, prod

def deficits(total, d):
    if d == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in deficits(total - i, d - 1):
                yield (i,) + tail

def selections(q, enforce_tags):
    rows = []
    for a,b,d in product(range(q), repeat=3):
        if enforce_tags and not (a%2 == b%2 == d%2):
            continue
        x = ((-2*a+4*d)%q, (-4*a-2*b)%q, (-4*b-2*d)%q)
        z = 3*q-sum(x)-a-b-d
        if 0 <= z < q:
            rows.append((z,*x,a,b,d))
    return rows

for q in (8,16):
    rows = selections(q, True)
    choose = [[comb(i,j) for j in range(i+1)] for i in range(q)]
    smallest = None
    profiles = 0
    shapes = []
    for ds in deficits((q-6)//2,7):
        m = tuple(q-1-2*h for h in ds)
        hits = [s for s in rows if all(a<=b for a,b in zip(s,m))]
        n = sum(prod(choose[b][a] for b,a in zip(m,s)) for s in hits)
        entry = (n,m,len(hits),hits[:1])
        if smallest is None or n < smallest[0]:
            smallest = entry
        if q == 8:
            print("q8",entry)
        profiles += 1
        shapes.append(len(hits))
    print("q,profiles,min/max feasible count-vectors,minimum indexed count and example:",
          q,profiles,(min(shapes),max(shapes)),smallest)

# For q=8r with even r, multiplying any untagged base solution by r
# annihilates its tags. The rounded capacities floor(m_i/r) are <=7
# and sum to at least ceil((48r-1-7(r-1))/r) >=42.
rows = selections(8, False)
misses = []
minimum = None
for ds in deficits(7,7):
    m = tuple(7-h for h in ds)
    h = sum(all(a<=b for a,b in zip(s,m)) for s in rows)
    if not h:
        misses.append(m)
    if minimum is None or h < minimum[0]:
        minimum = (h,m)
print("scaled grid: profiles, misses, minimum, first misses:",
      comb(13,6),len(misses),minimum,misses[:10])
```
