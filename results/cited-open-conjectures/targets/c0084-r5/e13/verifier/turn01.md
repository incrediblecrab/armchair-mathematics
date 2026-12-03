```python
from functools import cache

# Simple-root coordinates; doubling all Euclidean roots preserves reflections.
A = ((0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1))
def dot(a, b):
    return sum(u*v for u, v in zip(a, b))
G = tuple(tuple(dot(a, b) for b in A) for a in A)
I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
def mul(a, b):
    cols = tuple(zip(*b))
    return tuple(tuple(dot(row, col) for col in cols) for row in a)
def refl(r):
    row = tuple(dot(r, col) for col in zip(*G))
    norm = dot(row, r)
    assert all(2*c % norm == 0 for c in row)
    return tuple(tuple(I[i][j] - r[i]*(2*row[j]//norm) for j in range(4))
                 for i in range(4))
S = tuple(map(refl, I))

# Right Cayley BFS supplies exact lengths and a reduced word for every element.
elts, word, step = [I], {I: ()}, {}
for g in elts:
    step[g] = tuple(mul(g, s) for s in S)
    for i, h in enumerate(step[g]):
        if h not in word:
            word[h] = word[g] + (i,)
            elts.append(h)
def L(g):
    return len(word[g])
def read(digits):
    g = I
    for d in digits:
        g = step[g][int(d)-1]
    return g
def desc(g):
    return tuple(i+1 for i, h in enumerate(step[g]) if L(h) < L(g))

@cache
def lower(g):
    # Reduced subwords of one reduced word for g, retaining their products.
    D = {I}
    for i in word[g]:
        D |= {step[h][i] for h in D if L(step[h][i]) == L(h)+1}
    return frozenset(D)

roots = {r for g in elts for r in zip(*g) if min(r) >= 0}
T = {''.join(map(str, r)): refl(r) for r in sorted(roots)}
assert len(set(T.values())) == len(roots) == len(T) and set(T.values()) <= word.keys()

Jgroup = [I]
for g in Jgroup:
    for i in (1, 2):
        if step[g][i] not in Jgroup:
            Jgroup.append(step[g][i])
def maximal(g):
    return L(g) == max(L(mul(g, b)) for b in Jgroup)

negI = tuple(tuple(-v for v in row) for row in I)
w = mul(negI, read("14"))
x = read("123432132432")
z = mul(T["1120"], x)
u = step[z][2]
Iw = lower(w)
def missing(g):
    return tuple(k for k, t in T.items() if mul(t, g) not in Iw)
def record(g):
    m = missing(g)
    return dict(length=L(g), right_descents=desc(g), maximal=maximal(g),
                below_w=g in Iw, above_x=x in lower(g),
                degree=len(T)-len(m), defect=len(T)-len(m)-L(w), missing=m)

print("|W|, |W_J|, |T|, |I_w|:", len(elts), len(Jgroup), len(T), len(Iw))
print("BFS reduced word for w:", ''.join(str(i+1) for i in word[w]))
for name, g in [('w', w), ('x', x), ('z', z), ('z s3', u)]:
    print(name, record(g))
print("All upward reflection products at x:")
for k, t in T.items():
    y = mul(t, x)
    if x in lower(y) and x != y:
        print(k, record(y) if y in Iw else "outside I_w")
```
