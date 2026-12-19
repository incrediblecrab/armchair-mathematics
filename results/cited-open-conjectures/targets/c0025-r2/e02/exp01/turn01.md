```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from shutil import which
from importlib.util import find_spec

print("Local table tools:", {s: which(s) for s in ("gap", "sage")})
print("Python interfaces:", {s: find_spec(s) is not None for s in ("libgap", "sage", "gappy")})
for root in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")):
    if root.is_dir():
        print("Table packages in", root, sorted(p.name for p in root.glob("*")
              if any(s in p.name.lower() for s in ("ctbl", "atlas", "tomlib", "gap"))))

# M11: construct the ambient classes and the actual subgroup inclusions.
n = 11
I = bytes(range(n))
def cycles(*cs):
    p = bytearray(I)
    for c in cs:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i-1] = j-1
    return bytes(p)

def mul(p, q):
    return bytes(p[i] for i in q)

def inv(p):
    q = bytearray(n)
    for i, j in enumerate(p):
        q[j] = i
    return bytes(q)

def closure(gens, limit=None):
    seen, todo = {I}, [I]
    for x in todo:
        for a in gens:
            y = mul(a, x)
            if y not in seen:
                seen.add(y)
                if limit is not None and len(seen) > limit:
                    return None
                todo.append(y)
    return seen

def classes(group, gens):
    remaining = set(group)
    result = []
    pairs = [(a, inv(a)) for a in gens]
    while remaining:
        x = min(remaining)
        remaining.remove(x)
        orbit = [x]
        for y in orbit:
            for a, b in pairs:
                z = mul(a, mul(y, b))
                if z in remaining:
                    remaining.remove(z)
                    orbit.append(z)
        result.append(orbit)
    return result

def order(p):
    x, k = p, 1
    while x != I:
        x, k = mul(p, x), k+1
    return k

a = cycles(tuple(range(1, 12)))
b = cycles((3, 7, 11, 8), (4, 10, 5, 6))
G = closure([a, b])
assert len(G) == 7920
C = classes(G, [a, b])
ambient = {x: j for j, c in enumerate(C) for x in c}
orders = [order(c[0]) for c in C]
by_order = defaultdict(list)
for d, c in zip(orders, C):
    by_order[d].append(len(c))

def stabilizer(S):
    S = frozenset(S)
    return {p for p in G if all(p[i] in S for i in S)}

cases = [(f"{k}-set stabilizer", stabilizer(range(k))) for k in (1, 2, 3)]
for i in range(4, 11):
    H = stabilizer((0, 1, 2, 3, i))
    if len(H) == 120:
        cases.append(("Witt 5-block stabilizer", H))
        break

for c, d in zip(C, orders):
    if d == 2:
        for t in c:
            H = closure([a, t], limit=660)
            if H is not None and len(H) == 660:
                cases.append(("PSL2(11)", H))
                break
        if cases[-1][0] == "PSL2(11)":
            break
assert sorted(len(G)//len(H) for _, H in cases) == [11, 12, 55, 66, 165]

print("M11 ambient (order, class sizes):", sorted(by_order.items()))
for name, H in sorted(cases, key=lambda pair: -len(pair[1])):
    gens, K = [], {I}
    for h in sorted(H):
        if h not in K:
            gens.append(h)
            K = closure(gens)
            if K == H:
                break
    assert K == H
    HC = classes(H, gens)
    counts = Counter(order(c[0]) for c in HC)
    L = sum(sum(sorted(sizes)[:max(0, len(sizes)-counts[d])])
            for d, sizes in by_order.items())
    image = set()
    for c in HC:
        j = ambient[c[0]]
        assert all(ambient[h] == j for h in c)
        image.add(j)
    missed = sorted((d, len(c)) for j, (d, c) in enumerate(zip(orders, C))
                    if j not in image)
    D = sum(s for _, s in missed)
    assert L <= D
    print(name, "degree", len(G)//len(H), "sieve L", L, "exact D", D,
          "delta", Fraction(D, len(G)), "missed (order,size)", missed,
          "325D-89|G|", 325*D-89*len(G))
```
