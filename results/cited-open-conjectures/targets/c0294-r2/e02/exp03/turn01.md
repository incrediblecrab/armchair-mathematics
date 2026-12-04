```python
from collections import Counter
from itertools import combinations

F = range(5)
V = range(25)
ALL = (1 << 25) - 1
classes = [31 << (5 * x) for x in F]
lines = {(m, b): tuple(5*x + (m*x + b) % 5 for x in F)
         for m in F for b in F}
unions = [(m, B, sum(1 << v for b in B for v in lines[m, b]))
          for m in F for B in combinations(F, 3)]

# Bit 2*m reverses intercepts 0,1; bit 2*m+1 reverses 2,3,4.
def graph(bits):
    out, inc = [0]*25, [0]*25
    for (m, b), L in lines.items():
        sign = -1 if bits >> (2*m + (b >= 2)) & 1 else 1
        for x, u in enumerate(L):
            for d in (1, 2):
                v = L[(x + sign*d) % 5]
                out[u] |= 1 << v
                inc[v] |= 1 << u
    for v in V:
        assert out[v].bit_count() == inc[v].bit_count() == 10
        assert not out[v] & inc[v]
        assert out[v] | inc[v] == ALL ^ classes[v // 5]
    return out, inc

def hamilton(S, out, inc):
    rootbit = S & -S
    root = rootbit.bit_length() - 1
    path = [root]
    failed = set()

    def extend(u, left):
        if not left:
            return bool(out[u] & rootbit)
        key = (left << 5) | u
        if key in failed or not left & inc[root]:
            return False
        choices = left & out[u]
        while choices:
            bit = choices & -choices
            choices ^= bit
            v = bit.bit_length() - 1
            path.append(v)
            if extend(v, left ^ bit):
                return True
            path.pop()
        failed.add(key)
        return False

    return tuple(path) if extend(root, S ^ rootbit) else None

# Independent certificate check: recover the line from each ordered pair.
def arc(bits, u, v):
    x, y = divmod(u, 5)
    X, Y = divmod(v, 5)
    d = (X - x) % 5
    if not d:
        return False
    m = (Y - y) * pow(d, -1, 5) % 5
    b = (y - m*x) % 5
    return (d in (1, 2)) != bool(bits >> (2*m + (b >= 2)) & 1)

hits, survivors, examples = Counter(), [], {}
for bits in range(1024):
    out, inc = graph(bits)
    for attempt, (m, B, S) in enumerate(unions, 1):
        p = hamilton(S, out, inc)
        if p is None:
            continue
        assert len(p) == len(set(p)) == 15
        assert sum(1 << u for u in p) == S
        assert [(S & C).bit_count() for C in classes] == [3]*5
        assert all(arc(bits, u, v) for u, v in zip(p, p[1:] + p[:1]))
        hits[attempt] += 1
        if bits == 0x1b6 or attempt not in examples:
            examples[attempt] = (bits, m, B, [divmod(u, 5) for u in p])
        break
    else:
        survivors.append(bits)

print("regular settings:", 1024, "verified witnesses:", sum(hits.values()))
print("first successful union index (1-based):", dict(sorted(hits.items())))
print("surviving masks:", survivors)
if hits:
    print("example (mask, slope, intercepts, cycle):", examples[max(hits)])
```
