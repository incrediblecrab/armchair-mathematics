```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

# One graph and one edge order, chosen to realize both census endpoints
# in dense hyperplanes. Count actual labeled maximal chains directly.
vertices = tuple(range(7))
first = [(1,6), (0,1), (2,3), (4,5), (2,4), (1,2)]
order = first + [e for e in combinations(vertices,2) if e != (0,6) and e not in first]
assert len(order) == len(set(order)) == 20
bottom = tuple(1 << v for v in vertices)

@cache
def covers(p):
    where = {v:b for b in p for v in vertices if b & (1 << v)}
    by_pair = {}
    for label,(u,v) in enumerate(order):
        a,b = sorted((where[u],where[v]))
        if a != b:
            by_pair.setdefault((a,b),label)
    return tuple((tuple(sorted([z for z in p if z not in (a,b)] + [a|b])),label)
                 for (a,b),label in by_pair.items())

terms = defaultdict(lambda:[0,0,0])
descent_counts = Counter()
def visit(p,labels):
    for y,l in covers(p):
        seq = labels+(l,)
        if len(y) > 1:
            visit(y,seq)
        else:
            asc = sum(1 << i for i,(l1,l2) in enumerate(zip(seq,seq[1:])) if l1 < l2)
            descent_counts[31 ^ asc] += 1
            if not (asc & 16 or asc & (asc << 1)):
                terms[p][asc.bit_count()] += 1

visit(bottom,())
def partition(*blocks):
    return tuple(sorted(sum(1 << i for i in block) for block in blocks))
H1 = partition(range(6), [6])
H2 = partition([0,1,2,3,6], [4,5])
H3 = partition([0,2,3,4,5,6], [1])
for h in (H1,H2,H3):
    size = sum(any((z >> u) & (z >> v) & 1 for z in h) for u,v in order)
    a,b,c = terms[h]
    print("H, size, triple, 81S(-1/9), 625S(-3/25), 64S(-1/8):",
          [[i for i in vertices if z & (1 << i)] for z in h],size,(a,b,c),
          81*a-9*b+c,625*a-75*b+9*c,64*a-8*b+c)
assert terms[H1] == [120,1114,867] and terms[H2] == [0,1,8]
assert terms[H3] == [96,942,760]
a,b,c = (sum(row[k] for row in terms.values()) for k in range(3))
coef = [sum(z*comb(5-2*k,j-k) for k,z in enumerate((a,b,c)) if 0 <= j-k <= 5-2*k)
        for j in range(6)]
print("maximal chains:",sum(descent_counts.values()))
print("G, H* ascending, discriminant, 81G(-1/9):",(a,b,c),coef,b*b-4*a*c,81*a-9*b+c)
```
