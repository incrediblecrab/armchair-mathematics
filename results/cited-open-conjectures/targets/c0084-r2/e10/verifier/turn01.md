```python
from collections import deque
from functools import cache
from math import gcd

# Each matrix stores twice the linear map, so multiplication is exact.
E = tuple(tuple(2 * int(i == j) for j in range(4)) for i in range(4))
omega = tuple(tuple(-v for v in row) for row in E)

def divide(n, d):
    q, r = divmod(n, d)
    assert r == 0
    return q

@cache
def mul(A, B):
    cols = tuple(zip(*B))
    return tuple(tuple(divide(sum(x*y for x, y in zip(row, col)), 2)
                       for col in cols) for row in A)

def refl(v):
    n = sum(x*x for x in v)
    return tuple(tuple(E[i][j] - divide(4*v[i]*v[j], n)
                       for j in range(4)) for i in range(4))

S = dict(zip("abcd", map(refl, [
    (1,-1,-1,-1), (0,0,0,1), (0,0,1,-1), (0,1,-1,0)
])))

def words(gens):
    result = {E: ""}
    queue = deque([E])
    while queue:
        g = queue.popleft()
        for k in gens:
            h = mul(g, S[k])
            if h not in result:
                result[h] = result[g] + k
                queue.append(h)
    return result

W = words("abcd")
WJ = words("bc")
L = {g: len(word) for g, word in W.items()}
T = {mul(mul(g, s), tuple(zip(*g))) for g in W for s in S.values()}

def normal(t):
    row = next(r for r in (tuple(x-y for x, y in zip(a, b))
                           for a, b in zip(E, t)) if any(r))
    d = gcd(*row)
    if next(x for x in row if x) < 0:
        d = -d
    return tuple(x//d for x in row)

def word_product(word):
    g = E
    for k in word:
        g = mul(g, S[k])
    return g

x = word_product("abcdcbacbdcb")
w = mul(omega, word_product("ad"))
u = mul(refl((0,1,0,1)), x)
z = mul(u, S["b"])

# The subword criterion: retain each reduced subword product and a witness.
@cache
def ideal(top):
    paths = {E: ()}
    for i, k in enumerate(W[top], 1):
        for g, indices in list(paths.items()):
            h = mul(g, S[k])
            if L[h] == L[g] + 1 and h not in paths:
                paths[h] = indices + (i,)
    return paths

Iw = ideal(w)
def maximal(g):
    return all(L[mul(g, h)] <= L[g] for h in WJ)

def stats(g):
    omitted = sorted(normal(t) for t in T if mul(t, g) not in Iw)
    return dict(length=L[g], descents="".join(k for k in S if L[mul(g,S[k])] < L[g]),
                maximal=maximal(g), in_Iw=g in Iw, degree=len(T)-len(omitted),
                omitted=omitted)

print("|W|, |WJ|, |T|, |Iw|:", len(W), len(WJ), len(T), len(Iw))
print("2x, by columns:", tuple(zip(*x)))
print("reduced word for w:", W[w], "; positions for z:", Iw.get(z))
print("x<=u, u<=z, z<=w:", x in ideal(u), u in ideal(z), z in Iw)
for name, g in [('w', w), ('x', x), ('u', u), ('z', z)]:
    print(name, stats(g))

print("All upward reflection neighbors of x in Iw and M_J:")
for t in sorted(T, key=normal):
    y = mul(t, x)
    if y != x and x in ideal(y) and y in Iw and maximal(y):
        print(normal(t), stats(y))
```
