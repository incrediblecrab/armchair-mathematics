```python
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

# ATLAS local inputs: C_M(13A) = 13 x L3(3); the two order-13
# classes have different centralizer orders. For 13B the centralizer
# is 13^(1+2):SL2(3), with faithful action on the extraspecial
# group's quotient by its center, fixing the center pointwise.
K = 3 * 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
K3B = 3**13 * 2 * (2**13 * 3**7 * 5**2 * 7 * 11 * 13)
K3C = 3 * (2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31)
assert all(n % 13 == 0 and n % 169 != 0 for n in (K, K3B, K3C))

# Generate L3(3) faithfully on the 13 points of PG(2,3).
def point(v):
    a = next(x for x in v if x)
    return tuple(a*x % 3 for x in v)

pts = sorted({point(v) for v in product(range(3), repeat=3) if any(v)})
e = tuple(range(len(pts)))
def mul(g,h):
    return tuple(g[i] for i in h)
def inv(g):
    return tuple(g.index(i) for i in e)
def pw(g,n):
    r = e
    while n:
        if n & 1:
            r = mul(r,g)
        g = mul(g,g)
        n //= 2
    return r
def order(g):
    h = g
    n = 1
    while h != e:
        h = mul(h,g)
        n += 1
    return n

gens = []
for i,j in product(range(3), repeat=2):
    if i != j:
        gens.append(tuple(pts.index(point(tuple((x + (v[j] if k==i else 0)) % 3
                                               for k,x in enumerate(v)))) for v in pts))
def orbit(seed, step):
    seen = {seed}
    queue = [seed]
    for v in queue:
        for w in step(v):
            if w not in seen:
                queue.append(w)
                seen.add(w)
    return seen

L = orbit(e, lambda g: (mul(g,t) for t in gens))
assert len(L) == 5616
gg = [(g,inv(g)) for g in gens]
todo = set(L)
classes = []
while todo:
    h = min(todo)
    cl = orbit(h, lambda v: (mul(g,mul(v,gi)) for g,gi in gg))
    assert cl <= todo
    todo -= cl
    classes.append((h,order(h),len(L)//len(cl),cl))

threes = set()
for h,o,c,cl in classes:
    if o != 3:
        continue
    possible = {}
    for typ, n in zip(("3A","3B","3C"),(K,K3B,K3C)):
        # In C_M(h), <13A> is Sylow and its centralizer has order 13*c.
        ds = [d for d in (1,2,3,4,6,12) if n % (13*c*d)==0
              and n//(13*c*d) % 13 == 1]
        # C_M(3C)=3 x Th. The unique Th involution centralizer
        # 2^(1+8).A9 has no factor 13, so Th has no element of order 26.
        if typ == "3C" and c % 2 == 0:
            ds = []
        if ds:
            possible[typ] = ds
    print("local order 3: |C_L|", c, "possible Monster types/automizers", possible)
    assert possible
    if "3A" in possible:
        assert len(possible) == 1
        threes.update(cl)
assert len(threes) == 104
pairs = [(t,inv(t)) for t in threes if t < inv(t)]
A = Counter()
for h,o,c,cl in sorted(classes, key=lambda a:(a[1],a[2])):
    if o % 13 == 0:
        continue
    cc = sum(mul(h,t)==mul(t,h) for t,ti in pairs)
    ii = sum(mul(h,t)==mul(ti,h) for t,ti in pairs)
    status = "centralizer" if cc else "inversion only" if ii else "miss"
    A[status] += F(1,13*c)
    print("13A-part: order",13*o,"|C_M|",13*c,"central/inverted",(cc,ii),status)
    if gcd(13*o,6)==1:
        roots = sum(13*order(v)==39*o and pw(v,3)==h and pw(v,13*o) in threes
                    for v in L if order(v) % 13 != 0)
        assert bool(roots) == (status != "miss")
        print("  order",39*o,"roots of the specified element with 3A power:",roots)

# A 13A centralizes a 3A. Sylow conjugacy in K, and the fact that
# powers generating the same C13 have the same centralizer, now exclude
# every 13B from K. Since |H:K|=2, they are excluded from H as well.
# Count the entire 13B-part section, not just elements of prime order.
# In SL2(13) a nonidentity 13'-element has no eigenvalue 1, so every
# nonidentity complement element fixes only the center of the extraspecial
# group. Its coset contains exactly 13^2 conjugate 13'-lifts.
B = F(1 + 23*13**2, 24*13**3)
assert sum(A.values()) == F(9,169)
print("13A masses:",dict(A),"; 13B mass, all deranging:",B)

# The new sections cannot overlap the preceding ones: even 13*11 > 119.
old = F(4086727671031279,11451564916773520)
bound = old + A["miss"] + B
print("certified deranging mass:",bound,float(bound))
print("excess over target:",bound-F(89,325))
print("fixed-point mass at most:",1-bound,"versus",F(236,325))
```
