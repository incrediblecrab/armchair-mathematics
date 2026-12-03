```python
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import lcm

# At the hit order-3 representative, use the Ree isomorphism to identify
# the two SU3(2) factors of the cover. Fixed unipotents lift uniquely and
# are (u,u). The central kernel is (z,z^-1), so the extra rational
# conjugations act by opposite diagonal cosets in PGU3(2)/PSU3(2).
F = range(4)
M = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
bar = (0,1,3,2)
vec = list(product(F, repeat=3))
def dot(a,b):
    return M[bar[a[0]]][b[0]] ^ M[bar[a[1]]][b[1]] ^ M[bar[a[2]]][b[2]]
unit = [v for v in vec if dot(v,v) == 1]
GU = [(a,b,c) for a,b,c in permutations(unit,3)
      if dot(a,b) == dot(a,c) == dot(b,c) == 0]
def det(g):
    a,b,c = g
    x = 0
    for i,j,k in permutations(range(3)):
        x ^= M[a[i]][M[b[j]][c[k]]]
    return x
def mv(g,v):
    a,b,c = g
    return tuple(M[a[i]][v[0]] ^ M[b[i]][v[1]] ^ M[c[i]][v[2]]
                 for i in range(3))
def mul(g,h):
    return tuple(mv(g,v) for v in h)
def inv(g):
    return tuple(tuple(bar[g[i][j]] for i in range(3)) for j in range(3))
def conj(x,g):
    return mul(inv(g),mul(x,g))
I = ((1,0,0),(0,1,0),(0,0,1))
SU = [g for g in GU if det(g) == 1]
assert len(SU) == 216 and len(GU) == 648
unip = {x for x in SU if mul(mul(x,x),mul(x,x)) == I}
classes, label = [], {}
for x in sorted(unip):
    if x not in label:
        orb = {conj(x,g) for g in SU}
        label.update(dict.fromkeys(orb,len(classes)))
        classes.append(orb)
assert len(label) == len(unip) == 64
g = next(g for g in GU if det(g) == 2)
p = [label[conj(min(c),g)] for c in classes]
pinv = [p.index(i) for i in range(len(p))]
orders = [1 if I in c else 2 if mul(min(c),min(c)) == I else 4 for c in classes]
print("SU3(2): (unipotent order, class size, diagonal successor)",
      list(zip(orders,map(len,classes),p)))

def pair_rows():
    todo = set(product(range(len(p)),repeat=2))
    while todo:
        a,b = min(todo)
        orb = set()
        i,j = a,b
        while (i,j) not in orb:
            orb.add((i,j))
            i,j = p[i],pinv[j]
        todo.difference_update(orb)
        size = sum(len(classes[i])*len(classes[j]) for i,j in orb)
        assert 46656 % size == 0
        yield (3*lcm(orders[a],orders[b]),46656//size,
               any(i == j for i,j in orb))
three = list(pair_rows())

# At the hit order-5 representative the factors are a central C5 and
# Sp4(2) = S6. The Ree fixed subgroup of the latter is Sz(2) = 5:4,
# necessarily the full normalizer of a 5-cycle (of order 20 in S6).
def shape(p):
    rem = set(range(len(p)))
    out = []
    while rem:
        i = min(rem)
        n = 0
        while i in rem:
            rem.remove(i)
            n += 1
            i = p[i]
        out.append(n)
    return tuple(sorted(out))
affine = {tuple((a*i+b)%5 for i in range(5))+(5,)
          for a in range(1,5) for b in range(5)}
hit = {shape(p) for p in affine}
shapes = Counter(map(shape,permutations(range(6))))
five = [(5*lcm(*s),3600//n,s in hit) for s,n in shapes.items()
        if all(not (d & (d-1)) for d in s)]

def show(d,rows,c):
    assert sum(c//z for _,z,_ in rows) == (c & -c)**2
    print("semisimple order",d,
          "(element order, centralizer, meets Ree): multiplicity",
          sorted(Counter(rows).items()))
    return sum((Fraction(1,z) for _,z,h in rows if not h),Fraction())
b3 = show(3,three,46656)
b5 = show(5,five,3600)
G = 3311126603366400
parts = (Fraction(137476,202419),Fraction(1053109249,23781703680),b3,b5)
delta = sum(parts)
assert all((v*G).denominator == 1 for v in parts)
print("missed proportions: wholly missed semisimple parts, unipotent, hit 3-part, hit 5-part:",
      *parts)
print("missed counts:",*(int(v*G) for v in parts))
print("D =",delta*G,"of",G,"; delta =",delta,"; margin =",delta-Fraction(89,325))
```
