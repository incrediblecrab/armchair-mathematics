```python
from collections import Counter

# F_8 = F_2[r]/(r^3+r+1); bit j is the coefficient of r^j.
def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return c

def fpow(a, n):
    v = 1
    for _ in range(n):
        v = mul(v, a)
    return v

r = 2
points = [(x, y) for x in range(8) for y in range(8)] + [None]
index = {p: j for j, p in enumerate(points)}
I = bytes(range(65))
tail = bytes(range(65, 256))

def perm(f):
    p = bytes(index[f(v)] for v in points)
    assert sorted(p) == list(I)
    return p

def affine(f):
    return perm(lambda p: None if p is None else f(*p))

def comp(p, q):  # p after q
    return q.translate(p + tail)

def inv(p):
    q = bytearray(65)
    for j, k in enumerate(p):
        q[k] = j
    return bytes(q)

def conj(g, x):
    return comp(comp(g, x), inv(g))

def order(p):
    q, n = p, 1
    while q != I:
        q, n = comp(p, q), n + 1
    return n

# Suzuki ovoid: (1,x,y,N), N=x^6+xy+y^4, plus (0,0,0,1).
def reversal(p):
    if p is None:
        return (0, 0)
    if p == (0, 0):
        return None
    x, y = p
    n = fpow(x, 6) ^ mul(x, y) ^ fpow(y, 4)
    assert n != 0
    ni = fpow(n, 6)
    return mul(y, ni), mul(x, ni)

def U(a, b):
    return affine(lambda x, y: (x ^ a, y ^ b ^ mul(fpow(a, 4), x)))

t = U(1, 0)
h = affine(lambda x, y: (mul(r, x), mul(fpow(r, 5), y)))
w = perm(reversal)
F = affine(lambda x, y: (mul(x, x), mul(y, y)))
assert order(t) == 4 and order(F) == 3 and comp(t, F) == comp(F, t)

G = {I}
todo = [I]
while todo:
    g = todo.pop()
    for s in (t, h, w):
        v = comp(s, g)
        if v not in G:
            G.add(v)
            todo.append(v)
assert len(G) == 29120 and F not in G
assert all(conj(F, s) in G for s in (t, h, w))
z1, zr = U(0, 1), U(0, r)
assert comp(t, t) == z1 and zr in G
print("Suzuki group order:", len(G), "; point labels: 8*x+y, infinity=64")

ti = I
for i in (1, 2, 3):
    ti = comp(t, ti)
    a = comp(ti, F)
    C = {conj(g, a) for g in G}
    fibers = Counter(conj(v, a) for v in C)
    assert len(C) == 7280 and fibers.keys() <= C
    hist = Counter(fibers.get(v, 0) for v in C)

    y = conj(h, a)
    yp = conj(comp(h, zr), a)
    row = conj(y, a)
    assert y in C and yp in C and y != yp
    assert yp == comp(y, z1) and conj(yp, a) == row
    j = next(j for j in range(65) if y[j] != yp[j])
    print(f"i={i} order={order(a)} class={len(C)} row_image={len(fibers)}")
    print("  fiber size -> number of class elements:", sorted(hist.items()))
    print(f"  y=h*a*h^-1, yp=(h*zr)*a*(h*zr)^-1: "
          f"y[{j}]={y[j]}, yp[{j}]={yp[j]}; "
          f"row entries equal on all 65 points, common entry at 0={row[0]}")
```
