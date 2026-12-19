```python
from collections import Counter
from itertools import combinations
from math import comb, factorial
import sympy as S

# Independent check of the first obstruction, directly from the tree definitions.
# In preorder, the parent of the next vertex is on the path from the previous
# vertex to the root. This generates each rooted plane shape exactly once.
def shapes(parents, n):
    if len(parents) == n + 1:
        yield parents
        return
    j = len(parents) - 1
    while j >= 0:
        yield from shapes(parents + (j,), n)
        j = parents[j]

raw = Counter()
num_shapes = trees = 0
for par in shapes((-1,), 8):
    num_shapes += 1
    level = [0]*9
    children = [[] for _ in par]
    for j in range(1,9):
        level[j] = level[par[j]] + 1
        children[par[j]].append(j)
    ee = sum(level[j]%2 == 0 and len(c)%2 == 0 for j,c in enumerate(children))
    oe = sum(level[j]%2 == 1 and len(c)%2 == 0 for j,c in enumerate(children))
    for high in combinations(range(1,9), 3):
        lab = [0] + [1]*8
        for j in high:
            lab[j] = 2
        if any(lab[par[j]] > lab[j] for j in range(1,9)):
            continue
        if any(lab[a] > lab[b] for c in children for a,b in zip(c,c[1:])):
            continue
        trees += 1
        if ee//2 == 0:
            x = sum(lab[j] < 2 and level[j]%2 == 0 and
                    sum(lab[k] < 2 for k in c)%2 == 0 for j,c in enumerate(children))
            raw[x, oe//2] += 1
groups = {}
for x in sorted({x for x,j in raw}):
    row = [raw[x,j] for j in range(5)]
    assert row == row[::-1]
    a,b = row[0], row[1]-4*row[0]
    groups[x] = (a,b,row[2]-6*a-2*b)
P = [sum(raw[x,j] for x in groups) for j in range(5)]
print("Direct (5,3), i=0: shapes, valid trees, groups, P:", num_shapes, trees, groups, P)
a,b,c = (groups[0][j]+56*groups[4][j] for j in range(3))
print("G_0 + 56 G_4: coefficients, discriminant", (a,b,c), b*b-4*a*c)

# Keep the failed final block 3. Replace its prefix by either (p) or
# (1,1,p-2), for ALL odd p=9+2h, h>=0. Compute the exact quartic slice
# i=(p-5)/2 symbolically over Q[h], not by interpolation.
h = S.Symbol("h")
def R(c):
    return S.Poly(c, h, domain=S.QQ)
p = R(9+2*h)
zero, one = R(0), R(1)

def choose(u,k):
    if k < 0:
        return zero
    f = one
    for j in range(k):
        f *= u-j
    return f.mul_ground(S.Rational(1,factorial(k)))

def fixed_k(d,k):
    b = choose(d-k-1,k-1)
    return choose(d-k,k)+b, b

def fixed_slack(d,e):
    # e=d-2k is fixed even when k depends on h.
    top = (d+e).mul_ground(S.Rational(1,2))
    b = choose(top-1,e)
    return choose(top,e)+b, b

def numerator(l, pairs):
    (A,U),(B,V),(C,W) = pairs
    return l[0]*U*B*C + l[1]*A*V*C + l[2]*A*B*W

def pos(f):
    return f.eval(0)>0 and all(c>=0 for c in f.all_coeffs())

def nonneg(f):
    return all(c>=0 for c in f.all_coeffs())

def compact(fs):
    divisor = fs[0]
    for f in fs[1:]:
        divisor = S.gcd(divisor,f)
    out = [f.exquo(divisor).as_expr() for f in fs]
    scale = next((c for g in out for c in S.Poly(g,h).all_coeffs() if c),1)
    return [S.factor(g/scale) for g in out]

for tag, small, r in [
    ("(p,3)", [(1,0,0)], p),
    ("(1,1,p-2,3)", [(1,2,0),(1,0,2)], p-2)
]:
    # First insert r into the explicitly given monomials for the small prefix.
    # In the final insertion, a expansions of x increase y+z by 2a.
    # Target y+z=8, hence the four incoming x exponents are p-7+2a.
    rows = []
    for a in range(4):
        row = [zero]*5
        x = p-7+2*a
        for y in range(1,8-2*a,2):
            z = 8-2*a-y
            f = zero
            for l in small:
                k = (y+z-l[1]-l[2])//2
                if k < 0:
                    continue
                pairs = [fixed_k(r+l[0],k),fixed_slack(r+l[1],y),fixed_slack(r+l[2],z)]
                f += numerator(l,pairs).exquo(r)
            for b in range(4-a):
                c = 3-a-b
                Y,Z = y+3-2*b,z+3-2*c
                if min(Y,Z)<0:
                    continue
                w = numerator((x,y,z),[fixed_k(x+3,a),fixed_k(R(y+3),b),fixed_k(R(z+3),c)])
                row[Y//2] += (f*w).mul_ground(S.Rational(1,3))
        assert row == row[::-1]
        A = row[0]
        B = row[1]-4*A
        rows.append((A,B,row[2]-6*A-2*B))
    for j,(A,B,C) in enumerate(rows):
        assert nonneg(A) and nonneg(B) and pos(C) and nonneg(B*B-4*A*C)
        if j==1:
            assert pos(A) and pos(B) and pos(B*B-4*A*C)
        if j==3:
            assert A.is_zero and B.is_zero
    A,B,C = (sum((row[j] for row in rows), zero) for j in range(3))
    D = B*B-4*A*C
    assert all(pos(f) for f in (A,B,C,D))
    print(tag,"all h>=0: x=p-5 has two strictly negative roots; x=p-1 has a double zero;",
          "summed quartic has four simple negative roots.")
    print("x=p-5 gamma triple up to common scalar:",compact(rows[1]))
    print("Actual gamma triple up to common scalar:",compact([A,B,C]))
    # Exact threshold for changing ONLY the true weight of x=p-1.
    T = 4*A*rows[3][2]
    N = D+T
    derivative_numerator = N.diff()*T-N*T.diff()
    print("lambda*(p=9) =",N.eval(0)/T.eval(0),
          "; positive-coefficient proof of strict increase for all h>=0:",bool(pos(derivative_numerator)))
```
