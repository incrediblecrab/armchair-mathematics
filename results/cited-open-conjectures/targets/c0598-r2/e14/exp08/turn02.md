```python
from itertools import product, combinations

n = 57
D = (0, 1, 3, 13, 32, 36, 43, 52)
orbits = sorted({tuple(sorted({(s*a*t) % n for s in (-1, 1) for t in (1, 7, 49)}))
                 for a in range(1, n)}, key=min)
masks = (0, 1, 8, 128, 512)
def bits(xs):
    return sum(1 << x for x in xs)

def graph(a, b):
    P, L = [{x for j, o in enumerate(orbits) if m >> j & 1 for x in o}
            for m in (a, b)]
    return ([bits((i+x) % n for x in P) | bits(n+(i+x) % n for x in D)
             for i in range(n)] +
            [bits(n+(j+x) % n for x in L) | bits((j-x) % n for x in D)
             for j in range(n)])

def count_root(A, root):
    def extend(v, blocked, left):
        choices = A[v] & ~blocked
        if left == 1:
            return choices.bit_count()
        blocked |= A[v] | (1 << v)
        total = 0
        while choices:
            u = choices & -choices
            choices ^= u
            total += extend(u.bit_length()-1, blocked, left-1)
        return total
    return extend(root, 1 << root, 6)

# Find a single witness whose consecutive edges survive the smallest graph
# and whose nonconsecutive pairs are nonedges even in the largest union.
base = graph(0, 0)
union = graph(1 | 8 | 128 | 512, 1 | 8 | 128 | 512)
def common(path, blocked):
    if len(path) == 7:
        return path
    v = path[-1]
    choices = base[v] & ~blocked
    while choices:
        u = choices & -choices
        choices ^= u
        ans = common(path + [u.bit_length()-1], blocked | union[v] | (1 << v))
        if ans is not None:
            return ans
w = common([0], 1)
print("common witness (p_i=i, l_i=57+i):", w, flush=True)

T = {}
for a, b in product(masks, repeat=2):
    A = graph(a, b)
    if w is not None:
        assert all(bool(A[w[i]] & (1 << w[j])) == (j == i+1)
                   for i, j in combinations(range(7), 2))
    T[a, b] = (count_root(A, 0), count_root(A, n))
assert all(T[a,b] == T[b,a][::-1] for a,b in T)
print("P7 counts starting at p_0; rows=point, columns=line, mask order", masks)
for a in masks:
    print(a, [T[a,b][0] for b in masks])
print("l_0 counts independently verified to be the transpose")
totals = {ab: n*(x+y)//2 for ab,(x,y) in T.items()}
assert all(n*(x+y) % 2 == 0 for x,y in T.values())
print("unoriented P7s: min", min(totals.values()), "max", max(totals.values()),
      "zero pairs", [ab for ab, v in totals.items() if not v])
```
