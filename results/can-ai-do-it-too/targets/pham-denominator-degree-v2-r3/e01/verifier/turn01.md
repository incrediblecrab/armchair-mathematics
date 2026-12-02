```python
from functools import cache
import sympy as sp

S, T = "WBB", "WWBB"
word = (S+T)*2 + (T+S)*2
p = len(word)
w = tuple(int(c == "B") for c in word)
print("word, length, distinct rotations:", word, p, len({w[i:]+w[:i] for i in range(p)}))
x = sp.symbols("x")
zero, one, X = (sp.Poly(v, x, domain=sp.ZZ) for v in (0, 1, x))

# d_i=i-w_i, one-based: the original row has size m-d_i.
# A surviving original row gains one each step, so the next row is
# legal exactly when d_next <= d_previous+2. Equal rows are one move.
def moves(ds, prev):
    for j, d in enumerate(ds):
        if d > prev+2:
            break
        if not j or ds[j-1] != d:
            yield d, ds[:j]+ds[j+1:]

@cache
def finite(ds, prev):
    return one + X*sum((finite(rest, d) for d, rest in moves(ds, prev)), zero)

# Cut at the final B of the first BB|W. It is a singleton row,
# with a gap of 2 to the right. Only this row opens the right side.
# Once spent, returning to a remaining left row closes the right for good.
@cache
def split(ds, prev, gate):
    A, B = one, zero
    for d, rest in moves(ds, prev):
        if d == gate:
            B += X*finite(rest, d)
        else:
            a, b = split(rest, d, gate)
            A, B = A + X*a, B + X*b
    return A, B

row = {}
for i in range(p):
    u = w[i:]+w[:i]
    j = next(h for h in range(p)
             if u[h-1] == u[h] == 1 and u[(h+1)%p] == 0)
    ds = tuple(h+1-u[h] for h in range(j+1))
    prev = -u[-1]  # the root length is m-1+u[-1]
    assert ds.count(ds[-1]) == 1 and prev < ds[-1]
    A, B = split(ds, prev, ds[-1])
    row[i] = A, B, (i+j+1)%p

starts = sorted({n for _, _, n in row.values()})
for i in starts:
    a, b, j = row[i]
    print("block row:", i, j, a.as_expr(), b.as_expr())

# Solve g_i=A_i+B_i*g_next by unrolling the block cycle once.
G = {}
for s in starts:
    a, b, i = zero, one, s
    for _ in starts:
        c, d, i = row[i]
        a, b = a+b*c, b*d
    assert i == s
    G[s] = a, one-b
D = G[starts[0]][1]
assert all(d == D for _, d in G.values())
N = (one-X)*sum((a*D+b*G[j][0] for a,b,j in row.values()), zero)
common = N.gcd(D)
R, Q = N.exquo(common), D.exquo(common)
if Q.nth(0) == -1:
    R, Q = -R, -Q
print("unreduced D:", sp.factor(D.as_expr()))
print("canceled:", sp.factor(common.as_expr()))
print("reduced Q:", sp.factor(Q.as_expr()))
print("R ascending:", [R.nth(i) for i in range(R.degree()+1)])
print("degrees R,Q; gcd:", R.degree(), Q.degree(), R.gcd(Q).as_expr())
```
