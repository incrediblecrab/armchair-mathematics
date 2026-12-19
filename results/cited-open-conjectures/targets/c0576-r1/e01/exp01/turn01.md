```python
from itertools import combinations, product
from collections import Counter
from math import comb

E = 255
P = [17 << i for i in range(4)]
path = [P[1] | P[0], P[0] | P[2], P[2] | P[3]]
bad = {P[i] | P[j] for i,j in combinations(range(4),2) if (i,j) != (1,3)}
bases = [s for s in range(256) if s.bit_count() == 4 and s not in bad]
rk = [max((s & B).bit_count() for B in bases) for s in range(256)]
fl = [s for s in range(256) if all(rk[s | (1 << i)] > rk[s] for i in range(8) if not s >> i & 1)]
sub = lambda s,t: s & t == s
intervals = [(A,B,[G for G in fl if A != G != B and sub(A,G) and sub(G,B)])
             for A in fl for B in fl if A != B and sub(A,B)]
print("flats by rank:", sorted(Counter(rk[s] for s in fl).items()), "strict intervals:", len(intervals))

# Path only: a >= x+y and y+z from the disjoint H\P_i blocks above P_0,P_2;
# a >= x+z from the disjoint end hyperplanes in [empty,E].
def check_path(x,y,z):
    a = max(x+y,y+z,x+z)
    h = dict(zip(path,(x,y,z)))
    w = lambda s: a if s == E else h.get(s,0)
    for A,B,mid in intervals:
        v = [0]*8
        def put(mask,n):
            assert mask
            v[(mask & -mask).bit_length()-1] += n
        if B == E and A == 0:
            put(P[0],x)
            put(P[2],a-x)
        elif B == E and rk[A] == 1:
            put((A << 4 | A >> 4) & E,a)
        elif B == E and rk[A] == 2:
            for G in mid:
                put(G ^ A,w(G))
            put(B ^ A,a-sum(v))
        else:
            put(B ^ A,w(B)-w(A))
        assert sum(v) == w(B)-w(A)
        assert all(sum(v[i] for i in range(8) if (G ^ A) >> i & 1) >= w(G)-w(A) for G in mid)
    return a

C3 = lambda n: n*(n-1)*(n-2)//6
def score(a,x,y,z):
    return a**3-x**3-y**3-z**3, C3(a-1)-C3(x)-C3(y)-C3(z)

out = Counter()
for xyz in product(range(7),repeat=3):
    a = check_path(*xyz)
    V,Q = score(a,*xyz)
    if a < sum(xyz):
        out["below ambient path bound"] += 1
        out["big equalities there"] += int(V > 0 and Q == 0)
    out["big negative"] += int(V > 0 and Q < 0)
print("boundary grid 0..6:",dict(out),"seed:",score(2,1,1,1))

# Unbounded test, not a grid extrapolation. Sort heights X>=Y>=Z.
# Both V and Q are bounded below by replacing Z by Y, for integer Z>=0.
# For Y>=1 set Y=1+u, X=Y+d, a=X+Y+g. For Y=0, bigness
# requires a>=X+1; put a=X+1+g. These are cubic polynomials.
# Their complete Newton coefficients are iterated forward differences at zero.
def newton(f,n):
    result = {}
    for I in product(range(4),repeat=n):
        if sum(I)>3:
            continue
        c = sum((-1)**(sum(I)-sum(J)) *
                prod(comb(i,j) for i,j in zip(I,J))*f(*J)
                for J in product(*(range(i+1) for i in I)))
        if c:
            result[I] = c
    return result
from math import prod
for j,name in enumerate(("V","P(1)")):
    f = lambda u,d,g: score(2+2*u+d+g,1+u+d,1+u,1+u)[j]
    f0 = lambda X,g: score(X+1+g,X,0,0)[j]
    for label,coeff in [("Y>=1",newton(f,3)),("Y=0, big",newton(f0,2))]:
        print(name,label,"constant",coeff.get((0,)*(3 if label=="Y>=1" else 2),0),
              "nonzero coefficients",len(coeff),"negative coefficients",{k:v for k,v in coeff.items() if v<0})

cycle = [(1<<i) | (1<<((i+1)%8)) for i in range(8)]
print("cycle incidence (edge, k_L, path hyperplanes containing it):",
      [(i,sum(rk[H]==3 and sub(L,H) for H in fl),[j for j,H in enumerate(path) if sub(L,H)])
       for i,L in enumerate(cycle)])
```
