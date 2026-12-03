```python
from collections import Counter
from itertools import combinations, product

def primitive_model():
    one = (1, 0, 0, 0)
    for b, c, d in product(range(7), repeat=3):
        v, powers = one, []
        while True:
            powers.append(v)
            w, x, y, z = v
            v = (-3*z % 7, (w-b*z) % 7, (x-c*z) % 7, (y-d*z) % 7)
            if v == one:
                break
        if len(powers) == 2400:
            assert len(set(powers)) == 2400
            return (3, b, c, d, 1), powers
    raise AssertionError("no primitive model found")

poly, powers = primitive_model()
trace = []
for k in range(2400):
    conjugates = [powers[k*f % 2400] for f in (1, 7, 49, 343)]
    t = tuple(sum(column) % 7 for column in zip(*conjugates))
    assert t[1:] == (0, 0, 0)
    trace.append(t[0])
assert powers[400] == (3, 0, 0, 0)
assert all((trace[k] == 0) == (trace[k % 400] == 0) for k in range(2400))

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def adjacent(i, j):
    return i != j and trace[(25 + i + 49*j) % 2400] == 0

N = [sum(1 << j for j in range(400) if adjacent(i, j)) for i in range(400)]
closed = [v | (1 << i) for i, v in enumerate(N)]
ALL = (1 << 400) - 1
for i in range(400):
    assert N[i].bit_count() == 56 and all(adjacent(j, i) for j in indices(N[i]))
    assert N[(i+48) % 400] == (((N[i] << 48) & ALL) | (N[i] >> 352))

lines = []
for i in range(400):
    through = {closed[i] & closed[j] for j in indices(N[i])}
    assert len(through) == 8
    for L in through:
        assert L.bit_count() == 8 and all(L & ~closed[j] == 0 for j in indices(L))
    lines.append(sorted(through))
assert len(set().union(*lines)) == 400

orbit = [sum(1 << i for i in range(j, 400, 16)) for j in range(16)]
retained = [0] * 65536
rich = []
for m in range(1, 65536):
    bit = m & -m
    V = retained[m ^ bit] | orbit[bit.bit_length()-1]
    retained[m] = V
    if all(sum((L & V).bit_count() >= 6 for L in lines[i]) >= 6 for i in indices(m)):
        rich.append(m)

def components(V):
    while V:
        seen = todo = V & -V
        while todo and seen != V:
            b = todo & -todo
            new = N[b.bit_length()-1] & V & ~seen
            todo = (todo ^ b) | new
            seen |= new
        yield seen
        V ^= seen

cases = [(m, C) for m in rich for C in components(retained[m])]
print("Modulus coefficients constant-first:", poly, "; point i = [a^i], orbit i mod 16")
print("Masks tested:", 65535, "line-rich:", len(rich), "by orbit count:",
      sorted(Counter(m.bit_count() for m in rich).items()))
print("Components:", len(cases), "disconnected rich masks:", len(cases) - 0 -
      sum(1 for m in rich if next(components(retained[m])) == retained[m])
      if len(cases) == len(rich) else sum(next(components(retained[m])) != retained[m] for m in rich))

def find_path(V, starts):
    def extend(path, free):
        if len(path) == 8:
            return path
        if free.bit_count() < 8 - len(path):
            return None
        u = path[-1]
        rest = free & ~closed[u]
        for v in indices(free & N[u]):
            found = extend(path + (v,), rest)
            if found is not None:
                return found
        return None
    for s in starts:
        found = extend((s,), V ^ (1 << s))
        if found is not None:
            return found
    return None

def certificate(path):
    assert len(path) == len(set(path)) == 8
    assert all(adjacent(path[i], path[j]) == (j == i+1)
               for i, j in combinations(range(8), 2))
    support = sum(1 << o for o in {v % 16 for v in path})
    vertices = sum(1 << v for v in path)
    return support, vertices, path

remaining = cases[:]
chosen = []

def apply_witness(w):
    global remaining
    support, vertices, path = w
    old = len(remaining)
    remaining = [(m, C) for m, C in remaining if vertices & ~C]
    assert len(remaining) < old
    chosen.append(w)
    print("P8: orbit mask %04x, exponents %s, newly covered components %d"
          % (support, path, old-len(remaining)))

for width in (1, 2):
    if not remaining:
        break
    bank = []
    for J in combinations(range(16), width):
        m = sum(1 << j for j in J)
        if not any(m & ~s == 0 for s, C in remaining):
            continue
        # Translation by 48 is transitive on each starting orbit.
        p = find_path(retained[m], J)
        if p is not None:
            bank.append(certificate(p))
    while bank and remaining:
        count, i = max((sum(w[1] & ~C == 0 for _, C in remaining), i)
                       for i, w in enumerate(bank))
        if count == 0:
            break
        apply_witness(bank.pop(i))

path_free = []
while remaining:
    m, C = remaining[0]
    p = find_path(C, indices(C))
    if p is None:
        path_free.append(remaining.pop(0))
    else:
        apply_witness(certificate(p))

assert all(any(vertices & ~C == 0 for _, vertices, _ in chosen)
           for case in cases if case not in path_free for _, C in [case])
print("Witnesses:", len(chosen), "P8-free rich components:", len(path_free))
for m, C in path_free:
    print("Candidate mask %04x, component exponents:" % m, list(indices(C)))
```
