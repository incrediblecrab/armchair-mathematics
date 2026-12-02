```python
from math import comb
from collections import defaultdict
from sympy import ZZ, Poly, Rational, symbols
from sympy.polys.rings import ring

R, q, Q = ring("q,Q", ZZ)
one, zero = R.one, R.zero

def gaussian_table(t):
    A = [[one]]
    for n in range(1, 7):
        row = [one]
        for k in range(1, n):
            row.append(A[n-1][k-1] + t**k * A[n-1][k])
        A.append(row + [one])
    return A

A, B = gaussian_table(q), gaussian_table(Q)
flags = []
for mask in range(32):
    i, inside, outside = 0, one, zero
    for j in range(1, 6):
        if mask & (1 << (j-1)):
            d = j-i
            ii = A[5-i][d]
            oo = B[6-i][d]
            io = oo - B[5-i][d]
            inside, outside = inside*ii, inside*io + outside*oo
            i = j
    flags.append(inside + outside)

beta = flags[:]
for k in range(5):
    for mask in range(32):
        if mask & (1 << k):
            beta[mask] = beta[mask] - beta[mask ^ (1 << k)]

g = [zero, zero, zero]
for s in range(16):
    if not (s & (s << 1)):
        k = s.bit_count()
        g[k] = g[k] + beta[31 ^ s]
D = g[1]**2 - 4*g[0]*g[2]

def value(p, a, b):
    return sum(int(c)*a**i*b**j for (i,j),c in p.items())

assert [value(p,1,1) for p in g] == [1,52,136]
for k,p in enumerate([*g,D]):
    deg = max(j for i,j in p)
    print(("g0","g1","g2","D")[k], "degree in Q", deg, "leading coefficient in q",
          sorted((i,int(c)) for (i,j),c in p.items() if j == deg))
for a,b in [(2,4),(2,8),(3,9)]:
    print("q,Q =",a,b,"gamma =", [value(p,a,b) for p in g], "D =",value(D,a,b))

# Direct independent evaluation of Definitions 2.4, 2.8 and 3.1.
# Z acts on vectors constant on each upward-count type; inversion and
# interval-rank twists preserve this action.
from sympy import Matrix, eye
types = [(0,"I")] + [(i,t) for i in range(1,6) for t in ("I","O")] + [(6,"O")]
def zentry(left,right):
    i,t = left
    j,u = right
    d = j-i
    if d <= 0:
        return int(left == right)
    if t == "O" and u == "I":
        return 0
    if u == "I":
        return value(A[5-i][d],2,4)
    c = B[6-i][d]
    if t == "I" and d <= 5-i:
        c = c - B[5-i][d]
    return value(c,2,4)

Z = Matrix([[zentry(l,r) for r in types] for l in types])
mu = Z.inv()
for x in range(2,8):
    revmu = Matrix(12,12,lambda i,j: mu[i,j]*x**(types[j][0]-types[i][0])
                   if mu[i,j] else 0)
    revchi = revmu*Z
    bar = -eye(12)
    for i in range(12):
        for j in range(i+1,12):
            bar[i,j] = (-1)**(types[j][0]-types[i][0])*revchi[i,j]/(x-1)
    direct = -bar.inv()[0,11]
    assert direct == sum(value(p,2,4)*x**k*(1+x)**(5-2*k) for k,p in enumerate(g))
print("Definition-level check passed at (2,4), x=2,...,7")

# Coefficient certificate on a whole parameter region:
# expand D(2+a, (2+a)^power + b) using integer binomial transforms.
def shifted(p,power):
    tmp, out = defaultdict(int), defaultdict(int)
    for (i,j),c in p.items():
        for k in range(j+1):
            tmp[i+power*(j-k),k] += int(c)*comb(j,k)
    for (h,k),c in tmp.items():
        if c:
            for t in range(h+1):
                out[t,k] += c*comb(h,t)*2**(h-t)
    return {e:c for e,c in out.items() if c}

for power in (1,2):
    C = shifted(D,power)
    print("Q=q^%d+b, q=2+a:" % power, "nonzero coefficients",len(C),
          "negative",sum(c<0 for c in C.values()), "minimum nonzero",min(C.values()),
          "constant",C.get((0,0),0), "bidegrees",tuple(max(e[i] for e in C) for i in range(2)))

z = symbols("z")
for a in (2,3,4,5,7,8,9,16):
    coeff = defaultdict(int)
    for (i,j),c in D.items():
        coeff[j] += int(c)*a**i
    p = Poly.from_dict({(j,):v for j,v in coeff.items()}, z, domain=ZZ)
    roots = p.intervals(inf=0, eps=Rational(1,100))
    print("q =",a,"nonnegative Q-root isolators with multiplicities:",roots,
          "D(q^2) sign:",int(p.eval(a*a)>0) if isinstance(p.eval(a*a)>0,bool)
          else (1 if p.eval(a*a)>0 else -1 if p.eval(a*a)<0 else 0))
```
