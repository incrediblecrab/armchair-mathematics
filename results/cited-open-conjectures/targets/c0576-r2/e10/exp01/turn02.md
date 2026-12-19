```python
from itertools import combinations, product
from collections import Counter
from math import comb

def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (19 if x & 8 else 0)
        y >>= 1
    return z

def mask(xs):
    return sum(1 << x for x in xs)

def sub(X, Y):
    return X & Y == X

pts = range(17)
E = mask(pts)
f = [mul(mul(x,x), mul(x,x)) for x in range(16)] + [16]
T = mask(x for x in pts if f[x] == x)
def image(X, g):
    return mask(g[x] for x in pts if X >> x & 1)

gens = [
    [x ^ 1 for x in range(16)] + [16],
    [mul(2,x) for x in range(16)] + [16],
    [16] + [next(y for y in range(1,16) if mul(x,y)==1) for x in range(1,16)] + [0]
]
H, todo = {T}, [T]
while todo:
    X = todo.pop()
    for g in gens:
        Y = image(X,g)
        if Y not in H:
            H.add(Y)
            todo.append(Y)
L = [mask(s) for s in combinations(pts,2)]
assert len(H) == 68 and all(sum(sub(mask(s),X) for X in H)==1 for s in combinations(pts,3))
assert {image(X,f) for X in H} == H
types = Counter((X&T).bit_count() for X in H-{T})
print("external planes by intersection size:", sorted(types.items()))

pencils = {}
for l in L:
    if sub(l,T):
        ext = {X for X in H-{T} if sub(l,X)}
        pairs = {tuple(sorted((X,image(X,f)))) for X in ext}
        assert len(ext)==4 and len(pairs)==2
        assert all(X!=Y and X in ext and Y in ext for X,Y in pairs)
        pencils[l] = pairs
assert len(pencils)==10

flats = [0] + [1<<p for p in pts] + L + sorted(H) + [E]
intervals = [(P,B,[G for G in flats if G!=P and G!=B and sub(P,G) and sub(G,B)])
             for P in flats for B in flats if P!=B and sub(P,B)]
for a in (5,6,7):
    h = a-2
    # Disjoint planes use [empty,E]; one-point intersections use [p,E].
    # Outside the common endpoint all witness coordinates are nonnegative:
    # singleton constraints in the former case, binary pair heights in the latter.
    upper = {X:a-h for X in H-{T} if (X&T).bit_count()<=1}
    for l,pairs in pencils.items():
        # Frobenius forces the four external heights to be u,u,v,v.
        # [p,H] forces each height >= c_l; [l,E] gives the sum cap.
        feasible = [(u,v) for c,u,v in product(range(2), range(h+1), range(h+1))
                    if min(h,u,v)>=c and h+2*u+2*v<=a+4*c]
        for j,pair in enumerate(sorted(pairs)):
            for X in pair:
                upper[X] = max(s[j] for s in feasible)
    assert set(upper)==H-{T} and max(upper.values())==2
    Qfloor = comb(a-1,3)-comb(h,3)-sum(comb(u,3) for u in upper.values())

    # Attainment: z(F)=h*1[T subset F]+2*1[E subset F].
    def z(F):
        return h*sub(T,F)+2*sub(E,F)
    for P,B,inside in intervals:
        mass = Counter()
        for S,w in [(T,h),(E,2)]:
            if sub(S,B) and not sub(S,P):
                new = S & ~P
                mass[new & -new] += w
        assert sum(mass.values())==z(B)-z(P)
        assert all(sum(w for e,w in mass.items() if e&G)>=z(G)-z(P) for G in inside)

    # Independent simplicial degree check: D=2*h_E+h*h_T.
    # Of h_E^(3-j)*h_T^j, exactly j=3 fails the rank-of-union rule.
    deg = [int(all((3 if i else 4)>=i+1 for i in range(j+1))) for j in range(4)]
    V = sum(comb(3,j)*2**(3-j)*h**j*deg[j] for j in range(4))
    # Signed degree-three component of (1-h_E)*(1-h_T)^h.
    Q = comb(h,2)*deg[2]+comb(h,3)*deg[3]
    assert Q == Qfloor and V == a**3-h**3
    print("a",a,"external height bounds",dict(Counter(upper.values())),
          "sharp minimum Q",Q,"attaining V",V,"interval witnesses",len(intervals),
          "Q<=-1 infeasible")
```
