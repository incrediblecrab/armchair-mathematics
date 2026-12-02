```python
from collections import Counter, defaultdict

k, q = 18, 5
zero = bytes(k + 1)
choices = [tuple(c for c in range(q) if c != old) for old in range(q)]

def neighbor(v, from_left, color):
    w = bytearray(k + 1)
    w[0] = color
    l, r = (v, w) if from_left else (w, v)
    for i in range(2, k + 1):
        rhs = r[0] * l[i-2] if i % 4 in (2, 3) else l[0] * r[i-2]
        w[i] = (rhs - v[i]) % q
        if i == 2 and not from_left:
            w[1] = w[2]
    return bytes(w)

def arms(start_left, length):
    path = bytearray([0])
    def walk(v, left, old, depth):
        if depth == length:
            yield v, bytes(path)
            return
        for c in ((1,) if depth == 0 else choices[old]):
            path.append(c)
            yield from walk(neighbor(v, left, c), not left, v[0], depth + 1)
            path.pop()
    yield from walk(zero, start_left, 0, 0)

short = defaultdict(list)
nr = 0
for terminal, b in arms(False, 10):
    short[terminal].append(b)
    nr += 1

nl = equal = compatible = 0
witness = None
for terminal, a in arms(True, 11):
    nl += 1
    for b in short.get(terminal, ()):
        equal += 1
        if a[-2] != b[-2]:
            compatible += 1
            if witness is None:
                witness = a, b, terminal

assert (nl, nr) == (4**10, 4**9)
print("arms (left,right):", nl, nr)
print("full endpoint matches:", equal, "compatible pairs:", compatible)

if witness is not None:
    a, b, terminal = witness
    colors = a[:1] + b + a[-2:0:-1]  # zero edge, B forward, A backward
    assert len(colors) == 22
    vertices = [zero]
    for j in range(1, 23):
        vertices.append(neighbor(vertices[-1], j % 2 == 1, colors[j % 22]))
    assert vertices[22] == zero and vertices[1] == zero
    assert vertices[11] == terminal
    vertices.pop()

    residuals, differences = Counter(), []
    for j, v in enumerate(vertices):
        w = vertices[(j + 1) % 22]
        l, r = (v, w) if j % 2 == 0 else (w, v)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, k + 1):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            residuals[(l[i] + r[i] - rhs) % q] += 1
        u = vertices[(j + 2) % 22]
        assert u != v
        differences.append((u[0] - v[0]) % q)
    assert residuals == {0: 374} and 0 not in differences

    print("arms including starts (A,B):", list(a), list(b))
    print("meeting right vertex:", list(terminal))
    print("cyclic (left,right) color pairs:", list(zip(colors[::2], colors[1::2])))
    print("incidence residual histogram:", dict(residuals))
    print("cyclic two-step color differences:", differences)
    print("distinct tagged vertices:", len({(j % 2, v) for j, v in enumerate(vertices)}))
```
