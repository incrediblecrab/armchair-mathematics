```python
from itertools import product, combinations
from collections import Counter

def powers_of_x(f):
    v = (1, 0, 0, 0)
    powers = []
    for _ in range(80):
        powers.append(v)
        w = (0,) + v[:3]
        v = tuple((w[i] - v[3]*f[i]) % 3 for i in range(4))
    if v == powers[0] and len(set(powers)) == 80:
        return powers

for f in product(range(3), repeat=4):
    p = powers_of_x(f)
    if p is not None:
        break
else:
    raise AssertionError("no primitive polynomial")

D = set()
for j in range(40):
    tr = tuple(sum(p[j*m % 80][i] for m in (1, 3, 9, 27)) % 3
               for i in range(4))
    assert tr[1:] == (0, 0, 0)
    if tr[0] == 0:
        D.add(j)
assert p[40] == (2, 0, 0, 0)
assert len(D) == 13 and {3*d % 40 for d in D} == D
assert all(len(D & {(d+t) % 40 for d in D}) == 4 for t in range(1, 40))
A = tuple(a for a in range(40) if -a % 40 not in D)
assert len(A) == 27
print("monic quartic coefficients (constant first, leading 1 omitted):", f)
print("D:", sorted(D), flush=True)

V = (1 << 40) - 1
rows = {}
for i, j in product(range(4), repeat=2):
    for a, b in product(A, repeat=2):
        rows[i,j,a,b] = sum(1 << y for y in range(j, 40, 4)
                            if y != i and (y-i-a) % 40 not in D
                            and (i-y-b) % 40 not in D)

def graph(t):
    base = [sum(rows[i,j,t[i],t[j]] for j in range(4)) for i in range(4)]
    return [((base[x%4] << (x//4*4)) & V) | (base[x%4] >> (40-x//4*4))
            for x in range(40)]

def connected(g):
    reached = todo = 1
    while todo and reached != V:
        bit = todo & -todo
        new = g[bit.bit_length()-1] & ~reached
        reached |= new
        todo = (todo ^ bit) | new
    return reached == V

subsets = [s for n in range(1, 5) for s in combinations(range(4), n)]
mask = {s: sum(1 << x for x in range(40) if x % 4 in s) for s in subsets}

def find_path(g, s):
    def extend(x, allowed, length):
        if length == 6:
            return (x,)
        choices = allowed & g[x]
        after = allowed & ~g[x]
        while choices:
            bit = choices & -choices
            choices ^= bit
            z = extend(bit.bit_length()-1, after, length+1)
            if z is not None:
                return (x,) + z
    for start in s:  # every endpoint translates here by a multiple of four
        z = extend(start, mask[s] ^ (1 << start), 1)
        if z is not None:
            return z

def check_witness(t, z):
    assert len(set(z)) == 6
    for i, j in combinations(range(6), 2):
        x, y = z[i], z[j]
        edge = ((y-x-t[x%4]) % 40 not in D and (x-y-t[y%4]) % 40 not in D)
        assert edge == (j == i+1)

def orbit(t):
    out = set()
    for m in (1, 3, 9, 27):
        for shift in range(4):
            q = [None]*4
            for i, a in enumerate(t):
                q[(m*i+shift) % 4] = m*a % 40
            out.add(tuple(q))
    return out

digit = {a: i for i, a in enumerate(A)}
def idx(t):
    a,b,c,d = t
    return ((digit[a]*27+digit[b])*27+digit[c])*27+digit[d]

seen = bytearray(27**4)
cached = {}
counts = Counter()
orbits = Counter()
examples = {}
survivors = []
for t in product(A, repeat=4):
    if seen[idx(t)]:
        continue
    o = orbit(t)
    for u in o:
        h = idx(u)
        assert not seen[h]
        seen[h] = 1
    g = graph(t)
    if not connected(g):
        key = "disconnected"
    else:
        for s in subsets:
            if len(s) < 4:
                h = (s, tuple(t[i] for i in s))
                if h not in cached:
                    cached[h] = find_path(g, s)
                z = cached[h]
            else:
                z = find_path(g, s)
            if z is not None:
                check_witness(t, z)
                key = "connected, P6, minimum residue classes = " + str(len(s))
                examples.setdefault(key, (t, z))
                break
        else:
            key = "connected, P6-free"
            survivors.append((t, len(o)))
    counts[key] += len(o)
    orbits[key] += 1

assert all(seen) and sum(counts.values()) == 531441
print("tuple counts:", dict(sorted(counts.items())))
print("orbit counts:", dict(sorted(orbits.items())))
print("example (offsets, checked induced path) per rejection type:", examples)
print("connected P6-free orbit count:", len(survivors))
print("first surviving (representative, orbit size) pairs:", survivors[:100])
```
