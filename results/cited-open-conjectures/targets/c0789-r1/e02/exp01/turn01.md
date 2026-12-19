```python
from itertools import product, permutations
from collections import Counter

# If two M rows had the same parity, half their difference would have
# coordinate sum 0 but squared length (40+40-2*26)/4 = 7.
# A row cannot be all even either: its half would have sum 7 and norm^2 10.
# Mod 2 the row space is self-orthogonal, hence has dimension <= 3.
# The seven rows are thus exactly its nonzero words. The same holds for
# columns (M has column sums 14 and M^t M = 14I+26J, by invertibility).
# Up to independent row/column permutations, parity is the dot-product table.
P = [[(i & j).bit_count() % 2 for j in range(1,8)] for i in range(1,8)]
def rows(p):
    out = []
    def visit(t, left, sq):
        if len(t) == 7:
            if left == sq == 0:
                out.append(t)
            return
        for x in range(p[len(t)], min(left, 6)+1, 2):
            if x*x <= sq:
                visit(t+(x,), left-x, sq-x*x)
    visit((),14,40)
    return out

R = [rows(p) for p in P]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def ids(b):
    while b:
        x = b & -b
        yield x.bit_length()-1
        b ^= x
compat = {(i,a,j):sum(1<<b for b,y in enumerate(R[j]) if dot(x,y)==26)
          for i,rs in enumerate(R) for a,x in enumerate(rs)
          for j in range(i+1,7)}
counts = Counter()
types = Counter()
examples = {}
def search(t, allowed):
    i = len(t)
    counts[i] += 1
    if i == 7:
        m = [R[h][a] for h,a in enumerate(t)]
        assert all(sum(col)==14 for col in zip(*m))
        sig = tuple(sorted(tuple(sorted(x)) for x in m))
        types[sig] += 1
        examples.setdefault(sig, m)
        return
    for a in ids(allowed[i]):
        new = allowed[:]
        for j in range(i+1,7):
            new[j] &= compat[i,a,j]
            if not new[j]:
                break
        else:
            search(t+(a,),new)
search((),[(1<<len(r))-1 for r in R])
print("rows per fixed parity:", list(map(len,R)))
print("nodes by depth (lookahead prunes empty domains):", sorted(counts.items()))
print("complete M with parity labels fixed:", sum(types.values()))
print("row type distributions:", len(types))
for sig,n in types.most_common(15):
    print(n, dict(Counter(sig)))
if examples:
    print("first M:", next(iter(examples.values())))
```
