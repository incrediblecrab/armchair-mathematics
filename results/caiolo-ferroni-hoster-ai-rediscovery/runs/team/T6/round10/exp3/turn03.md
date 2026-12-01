```python
from math import comb, gcd
from functools import reduce
from fractions import Fraction as Q
import sympy as sp

# Sharpen the uniform gap by comparing the rank-ten ratio polynomial
# with the smallest pair ratio of the limiting Gamma polynomial.
s = sp.Symbol("s")
ys = range(2, 9)
V = sp.Matrix([[y**(6-j)*(y*y+1)**j for j in range(7)] for y in ys]).inv()
den = int(sp.ilcm(*(a.q for a in V)))
adj = [[int(den*V[i,j]) for j in range(7)] for i in range(7)]

def det4(a):
    prev, sign = 1, 1
    for i in range(3):
        if not a[i][i]:
            h = next((h for h in range(i+1,4) if a[h][i]), None)
            if h is None:
                return 0
            a[i],a[h] = a[h],a[i]
            sign = -sign
        z = a[i][i]
        for j in range(i+1,4):
            for h in range(i+1,4):
                a[j][h] = (z*a[j][h]-a[j][i]*a[i][h])//prev
        prev = z
    return sign*a[3][3]

def ratio_poly(g):
    # For roots z_i, the output is (g_0*g_4)^3 times
    # prod_{i<j} [s - (z_i/z_j + z_j/z_i)].
    samples = []
    for y in ys:
        a = [[0]*4 for _ in range(4)]
        for i in range(1,5):
            for j in range(i):
                w = g[i]*g[j]*(y**j-y**i)
                for h in range(i-j):
                    a[i-1-h][j+h] += w
        n = det4(a)
        d = g[0]*g[4]*(y-1)**4
        assert n%d == 0
        samples.append(n//d)
    row = [sum(a*b for a,b in zip(w,samples)) for w in adj]
    assert all(c%den == 0 for c in row)
    row = tuple(c//den for c in row)
    assert row[-1] == (g[0]*g[-1])**3
    return row

def augmented(r, lower):
    f,h = [0]*(r+1),[0]*r
    for n,p in lower:
        delta = r+1-len(p)
        w = (-1)**(delta+1)*n
        for b,c in enumerate(p):
            z = w*c
            for i in range(delta):
                h[b+i] += z
                f[b+i] += z
            f[b+delta] += z
    return f,h

B = [[1]]
for r in range(1,10):
    B.append(augmented(r,[(comb(r,a),B[a]) for a in range(r)])[0])

def gamma(q):
    G,T,F = [],[],[]
    for j in range(8):
        v = (q**j-1)//(q-1)
        G.append([1 if i in (0,j) else G[j-1][i-1]+q**i*G[j-1][i]
                  for i in range(j+1)])
        T.append([comb(v,b)-sum(G[j][i]*T[i][b] for i in range(j))
                  for b in range(10)])
        if j==0:
            F.append([1])
            continue
        lower = [(G[j][i],F[i]) for i in range(j)]
        for i in range(2,j+1):
            vi = (q**i-1)//(q-1)
            lower.extend((G[j][i]*T[i][b],B[b]) for b in range(i,min(i+3,vi)))
        f,h = augmented(min(v,j+3),lower)
        F.append(f)
    g = []
    for j in range(5):
        g.append(h[j]-sum(a*comb(9-2*i,j-i) for i,a in enumerate(g)))
    return tuple(g)

limit_g = (1,502,13317,54064,31493)
raw = ratio_poly(limit_g)
lim = tuple(x//gcd(*raw) for x in raw)
P = sp.Poly.from_list(lim[::-1],s)
boxes = P.intervals(eps=sp.Rational(1,10**55))
assert len(boxes)==6 and all(m==1 for _,m in boxes)
(l,h),_ = boxes[0]
l,h = Q(int(l.p),int(l.q)),Q(int(h.p),int(h.q))
assert l>2
print("limiting primitive ratio polynomial in s=R+1/R, ascending",lim)
print("isolated least limiting R approx",float((l+(float(l)**2-4)**0.5)/2))

def sign_at_limit(row):
    # Cancel the degree-six term exactly before bounding the remainder.
    z = [a*lim[-1]-b*row[-1] for a,b in zip(row,lim)][:-1]
    if not any(z):
        return 0
    d = gcd(*z)
    z = [a//d for a in z]
    low = sum(a*(l if a>=0 else h)**i for i,a in enumerate(z))
    high = sum(a*(h if a>=0 else l)**i for i,a in enumerate(z))
    if low>0: return 1
    if high<0: return -1
    raise ArithmeticError("unresolved algebraic sign")

# Each coefficient of Gamma has q-degree <=54; the normalized
# resultant is homogeneous of degree 6, hence has q-degree <=324.
# Newton coefficients are enough because binom(q-4,m) >= 0 at field sizes.
rows = [ratio_poly(gamma(q)) for q in range(4,4+326)]
newton = []
while len(rows)>1:
    newton.append(rows[0])
    rows = [tuple(b-a for a,b in zip(x,y)) for x,y in zip(rows,rows[1:])]
assert rows == [(0,)*7] and len(newton)==325
signs = [sign_at_limit(w) for w in newton]
for z in (-1,0,1):
    ix = [i for i,c in enumerate(signs) if c==z]
    print("Newton coefficients with sign",z,": count",len(ix),
          "index range", (min(ix),max(ix)) if ix else None)
print("constant sign",signs[0],"small field signs",
      [(q,sign_at_limit(ratio_poly(gamma(q)))) for q in (2,3)])

# Also test all real u=q-4>=0, not just integer u, via the power basis.
from math import factorial
scale = factorial(324)
fall = [1]
power = [[0]*7 for _ in newton]
for m,w in enumerate(newton):
    z = [a*(scale//factorial(m)) for a in w]
    for j,c in enumerate(fall):
        for i,a in enumerate(z):
            power[j][i] += c*a
    fall = [(fall[j-1] if j else 0)-m*(fall[j] if j<len(fall) else 0)
            for j in range(len(fall)+1)]
ps = [sign_at_limit(w) for w in power]
print("power-basis sign ranges:",
      [(v,sum(x==v for x in ps),
        [i for i,x in enumerate(ps) if x==v][:1],
        [i for i,x in enumerate(ps) if x==v][-1:]) for v in (-1,0,1)])

D = 10**12
def floor_ratio(z):
    a,b = 5*D,6*D
    while b-a>1:
        m = (a+b)//2
        if Q(m,D)+Q(D,m) < z: a=m
        else: b=m
    return a
print("least limiting R x10^12 floors",floor_ratio(l),floor_ratio(h))
grid = ratio_poly(gamma(16))
print("threshold sign at grid minimizer",sign_at_limit(grid))
```
