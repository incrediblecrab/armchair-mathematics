```python
from itertools import product
from functools import reduce, lru_cache
from collections import Counter
import sympy as S

t = S.symbols("t")
orders = (1, 2, 3, 4, 6, 12)
B, N = 10, 10
one = S.Poly(1, t, domain=S.ZZ)
def poly(x):
    return S.Poly(x, t, domain=S.ZZ)
def rev(p):
    return poly(sum(p.nth(i)*t**(N-i) for i in range(N+1)))
def conv(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(B+1)]
unit = [1]+[0]*B
def shell(gauge):
    c = Counter(gauge(x,y) for x,y in product(range(-B,B+1), repeat=2))
    return [c[i] for i in range(B+1)]
tri = shell(lambda x,y:max(x+y,y-2*x,x-2*y))
hexagon = shell(lambda x,y:max(abs(x),abs(y),abs(x-y)))
line = [1]+[2]*B

# Q is the lattice free sum of a segment, a triangle and two hexagons.
# P is the free join of [0,2] and Q. In its triangulation every
# maximal simplex contains the endpoints of [0,2] and the origin of Q.
def polygon_faces(start,n):
    return [()] + [(start+i,) for i in range(n)] + [
        (start+i,start+(i+1)%n) for i in range(n)]
faces = {frozenset(a+b+c+d) for a,b,c,d in product(
    [(),(0,),(1,)],polygon_faces(2,3),polygon_faces(5,6),polygon_faces(11,6))}
g = (1,0,3,4,2) + tuple(11+(i+1)%6 for i in range(6)) + tuple(5+i for i in range(6))
def power(k):
    p = tuple(range(17))
    for _ in range(k):
        p = tuple(g[i] for i in p)
    return p
def cycles(F,p):
    left = set(F)
    lens = []
    while left:
        u = next(iter(left))
        v, n = u, 0
        while v in left:
            left.remove(v)
            v, n = p[v], n+1
        assert v == u
        lens.append(n)
    return tuple(sorted(lens))

# Recompute the ambient determinant from the integral action, not the fan.
C = S.Matrix([[0,-1],[1,-1]])
D = S.Matrix([[1,-1],[1,0]])
Z, I = S.zeros(2), S.eye(2)
twist = Z.row_join(I).col_join(D.row_join(Z))
A = S.diag(S.Matrix([[-1]]), C, twist)
assert A**12 == S.eye(7)
trace3, trace4 = [], []
for q in orders:
    k = 12//q
    p = power(k)
    W = poly((S.eye(7)-t*A**k).det())
    # Direct lattice-point counts. The pair of hexagon planes has no
    # nonzero fixed vector for any nonidentity power.
    shells = reduce(conv, [line if k%2==0 else unit, tri if k%3==0 else unit,
                           hexagon if q==1 else unit, hexagon if q==1 else unit])
    LQ = [sum(shells[:j+1]) for j in range(B+1)]
    LP = conv([2*j+1 for j in range(B+1)], LQ)
    HP = conv([int((W*poly((1-t)**3)).nth(j)) for j in range(B+1)], LP)

    # Count the interior carriers tau = {three common vertices} union F.
    kinds = Counter(cycles(F,p) for F in faces if frozenset(p[i] for i in F)==F)
    link = poly(0)
    recip = [poly(0),poly(0)]   # b=0 and the midpoint box point
    for ls,n in kinds.items():
        den = poly(reduce(lambda a,l:a*(1-t**l),ls,1))
        quot = W.exquo(den)
        f = sum(ls)
        link += n*poly(t**f)*quot
        for h in (0,1):
            recip[h] += n*poly(t**(3+f-h))*quot
    assert rev(recip[0]) == link and rev(recip[1]) == poly(t)*link
    assert poly(sum(v*t**j for j,v in enumerate(HP))) == link*poly(1+t)
    trace3.append(int(link.nth(3)))
    trace4.append(int(link.nth(4)))
    print("order",q,"stable interior carriers",sum(kinds.values()),
          "link cubic/quartic",trace3[-1],trace4[-1],
          "P cubic",HP[3],"reciprocal verified separately for both boxes")

# Compute the suggested incidence pairing using primitive ray determinants.
rays = [S.eye(7)[:,0],-S.eye(7)[:,0]]
for block,start,n,T in [(2,1,3,C),(2,3,6,D),(2,5,6,D)]:
    for j in range(n):
        v = S.zeros(7,1)
        v[start:start+block,0] = T**j*S.Matrix([1,0])
        rays.append(v)
F3,F4 = {0,2,3},{5,6,11,12}
pair = []
for k in range(12):
    U = frozenset({power(k)[i] for i in F3}|F4)
    assert len(U)==7
    pair.append(1/abs(S.Matrix.hstack(*(rays[i] for i in sorted(U))).det()) if U in faces else 0)
print("orbit-sum intersection terms",pair,"total",sum(pair))
weights = [int(S.totient(q)) for q in orders]
print("link cubic/quartic traces",trace3,trace4,
      "multiplicities",[sum(a*b for a,b in zip(weights,row))//12 for row in (trace3,trace4)])
```
