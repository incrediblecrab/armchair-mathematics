```python
from itertools import product, combinations
from collections import Counter

# Independent intrinsic F4 computation. Roots are scaled by 2.
def dot(v, u):
    return sum(i*j for i, j in zip(v, u))

def neg(v):
    return tuple(-i for i in v)

roots = set(product((-1, 1), repeat=4))
for k in (1, 2):
    for js in combinations(range(4), k):
        for signs in product((-2, 2), repeat=k):
            v = [0]*4
            for j, s in zip(js, signs):
                v[j] = s
            roots.add(tuple(v))
R = sorted(roots)
ix = {v: j for j, v in enumerate(R)}
h = (8, 3, 2, 1)
pos = [i for i, v in enumerate(R) if dot(h, v) > 0]
assert len(R) == 48 and len(pos) == 24

def refl(n):
    def image(v):
        den = dot(n, n)
        k, rem = divmod(2*dot(n, v), den)
        assert not rem
        return ix[tuple(vj-k*nj for vj, nj in zip(v, n))]
    return bytes(map(image, R))

def mul(g, f):
    return bytes(g[i] for i in f)

one = bytes(range(48))
om = bytes(ix[neg(v)] for v in R)
ns = [(1,-1,-1,-1), (0,0,0,2), (0,0,2,-2), (0,2,-2,0)]
sim = dict(zip("abcd", map(refl, ns)))
simple_id = dict(zip("abcd", map(ix.get, ns)))
positive = set(pos)
rg = [(R[i], refl(R[i])) for i in pos]
basis = [(2,0,0,0), (0,2,0,0), (0,0,2,0), (0,0,0,2)]

def ev(s):
    g = one
    for ch in s:
        g = mul(g, sim[ch])
    return g

def invlen(g):
    return sum(g[i] not in positive for i in pos)

def desc(g):
    return "".join(ch for ch, i in simple_id.items() if g[i] not in positive)

def leq(u, topword):
    for ch in reversed(topword):
        if u[simple_id[ch]] not in positive:
            u = mul(u, sim[ch])
    return u == one

def im(g, v):
    return R[g[ix[v]]]

words, elements = {one: ""}, [one]
for g in elements:
    for ch, s in sim.items():
        f = mul(g, s)
        if f not in words:
            words[f] = words[g]+ch
            elements.append(f)
assert len(elements) == 1152 and all(invlen(g) == len(words[g]) for g in elements)
sx, sw, sz = "abcdcbacbdcb", "bacbacbcdcbacbcdcbacbc", "bcbacbdcbacbcdcbc"
x, w, z0 = map(ev, (sx, sw, sz))
assert w == mul(om, ev("ad")) and len(sw) == invlen(w) == 22
assert len(sx) == invlen(x) == 12 and leq(x, sw)

# Since w=Omega ad, a and d commute, and Omega reverses order,
# u<=w iff both a and d occur in the support of Omega u.
# Omitting a stabilizes P; omitting d stabilizes Q.
P, Q = (2,0,0,0), (2,2,0,0)
def inside(g):
    return im(g,P) != neg(P) and im(g,Q) != neg(Q)

I = {g for g in elements if leq(g, sw)}
assert I == {g for g in elements if inside(g)}
assert I == {g for g in elements if set("ad") <= set(words[mul(om,g)])}
assert desc(x) == desc(w) or set(desc(x)) & set(desc(w)) == set("bc")
assert set(desc(x)) & set(desc(w)) == set("bc")

# For u in the ideal, a left reflection can leave it only by sending
# uP to -P or uQ to -Q. Its normal must then be uP+P or uQ+Q.
def forbidden(g):
    assert g in I
    return tuple(n for n, t in rg if mul(t, g) not in I)

degrees = {g: 24-len(forbidden(g)) for g in I}
assert min(degrees.values()) == 22 and degrees[x] == 22
assert z0 in I and leq(x, words[z0]) and degrees[z0] == 23

# Independent degree calculation: delete each position of one reduced
# word per upper endpoint; keep nonreduced deletion products too.
up = {g: set() for g in I}
for g in I:
    s = words[g]
    down = {ev(s[:i]+s[i+1:]) for i in range(len(s))}
    assert len(down) == len(s) and down <= I
    for f in down:
        up[f].add(g)
assert all(degrees[g] == invlen(g) + len(up[g]) for g in I)

J = set("bc")
eligible = {y for y in up[x] if J <= set(desc(y))}
assert len(eligible) == 4 and all(degrees[y] == 22 for y in eligible)
above_pos = sorted((g for g in I if degrees[g] > 22 and leq(x, words[g])),
                   key=lambda g: (invlen(g), words[g]))
z = next(g for g in above_pos if J <= set(desc(g)))

def details(g):
    return dict(word=words[g] or "e", length=invlen(g), D=desc(g), degree=degrees[g],
                image_P=im(g,P), image_Q=im(g,Q), excluded_normals=forbidden(g))

print("w=Omega ad; ideal size =", len(I), "degree histogram =", dict(Counter(degrees.values())))
print("w:", details(w))
print("x:", details(x), "images of doubled basis:", [im(x,v) for v in basis])
print("original witness:", details(z0))
print("shortest positive witness:", details(above_pos[0]))
print("shortest positive witness in M_bc:", details(z))
print("all upward reflection labels at x, including outside endpoints:")
for n, t in rg:
    y = mul(t, x)
    if invlen(y) > invlen(x):
        print(n, "->", words[y], "length", invlen(y), "D", desc(y),
              "degree", degrees.get(y, "outside"),
              "eligible", y in eligible, "excluded", forbidden(y) if y in eligible else "")
print("positive eligible endpoints:", len([y for y in eligible if degrees[y] > 22]))
```
