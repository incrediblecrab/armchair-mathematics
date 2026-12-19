```python
from itertools import combinations

def mask(xs):
    return sum(1 << (x - 1) for x in xs)

def labels(m):
    return tuple(i + 1 for i in range(m.bit_length()) if m >> i & 1)

def adjacent(u, v):
    A, X = u
    B, Y = v
    I = A & B
    return u != v and (A == B or not I or (I.bit_count() == 1 and bool(I & X & Y)))

# Search at the smallest admissible n. Require disjoint consecutive supports
# and forbid chords even with two marks, so deleting marks preserves the path.
V = [(mask(A), mask(X)) for A in combinations(range(1, 8), 3)
     for X in combinations(A, 2)]
closed = [sum(1 << j for j, v in enumerate(V) if u == v or adjacent(u, v)) for u in V]
disjoint = [sum(1 << j for j, (B, _) in enumerate(V) if not A & B) for A, _ in V]
trits = [tuple(((A >> i) & 1) + ((X >> i) & 1) for i in range(7)) for A, X in V]

def witness(k):
    def extend(path, allowed, profile):
        if len(path) == k:
            return path
        u = path[-1]
        choices = allowed & disjoint[u]
        seen = set()
        while choices:
            bit = choices & -choices
            choices ^= bit
            v = bit.bit_length() - 1
            new = tuple(3 * a + b for a, b in zip(profile, trits[v]))
            key = tuple(sorted(new))
            if key in seen:
                continue
            seen.add(key)
            ans = extend(path + [v], allowed & ~closed[u], new)
            if ans is not None:
                return ans
        return None
    return extend([0], (1 << len(V)) - 1, trits[0])

for k in (6, 9):
    p = witness(k)
    if p is None:
        print("No common disjoint-step witness at n=7 for k =", k, flush=True)
        continue
    path = [V[i] for i in p]
    print("k =", k, "(support, two marks):", [(labels(A), labels(X)) for A, X in path])
    for s in (1, 2):
        vs = [(A, mask(labels(X)[:s])) for A, X in path]
        edges = [(i+1, j+1) for i, j in combinations(range(k), 2) if adjacent(vs[i], vs[j])]
        assert len(set(vs)) == k and edges == [(i, i+1) for i in range(1, k)]
        print("s =", s, "induced edges:", edges, flush=True)

# Seven fixed cop supports. Up to renaming outside [7], [10] includes
# every possible robber support, even when the actual n is greater than 10.
lines = {mask((a, b, a ^ b)) for a, b in combinations(range(1, 8), 2)}
assert len(lines) == 7
misses = []
for T in combinations(range(1, 11), 3):
    R = mask(T)
    if not any(R == L or not R & L for L in lines):
        misses.append(T)
print("Cop supports:", sorted(labels(L) for L in lines))
print("Undominated support types (all 120 labelled representatives checked):", misses)
```
