```python
from math import comb, factorial
from itertools import product
import sympy as S

u, v = S.symbols("u v")  # m=5+u, n=5+v
def P(expr):
    return S.Poly(expr, u, v, domain=S.QQ)

zero, one = P(0), P(1)
T = list(product(range(4), repeat=2))
T += [(4,j) for j in range(3)] + [(i,4) for i in range(3)] + [(4,4)]
def rank(t):
    return sum(t) - int(t == (4,4))

# 4 denotes a full side, not a four-element subset.
def side_z(i, j, width):
    if i == j:
        return one
    if j < 4:
        return P(comb(j,i))
    return P(S.prod(width-k for k in range(i)) / S.Integer(factorial(i)))

Z = {(s,t): side_z(s[0],t[0],5+u)*side_z(s[1],t[1],5+v)
     for s in T for t in T if all(i <= j for i,j in zip(s,t))}

# Solve A h = F[:,top] exactly, keeping coefficients in ascending x-degree.
top = (4,4)
h = {}
for s in sorted(T, key=rank, reverse=True):
    D = 7-rank(s)
    f = [zero]*(D+1)
    f[D] = (-1)**D * Z[s,top]
    for t, ht in h.items():
        if (s,t) not in Z:
            continue
        d = rank(t)-rank(s)
        a = (-1)**d * Z[s,t]
        for j, c in enumerate(ht):
            if not c.is_zero:
                ac = a*c
                for k in range(d+1):
                    f[j+k] = f[j+k]-ac
    h[s] = f

H = h[0,0]
assert H[7].is_zero and H[:7] == H[:7][::-1]
g = []
for k in range(4):
    g.append(H[k] - sum((comb(6-2*j,k-j)*g[j] for j in range(k)), zero))
a,b,c,d = g  # Q(y)=ay^3+by^2+cy+d; H(x)=x^3 Q((1+x)^2/x)
disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def stats(p):
    cs = p.coeffs()
    return (p.degree_list(), len(cs), min(cs), max(cs), p.nth(0,0))

print("H at (5,5), ascending:", [f.nth(0,0) for f in H[:7]])
print("Q at (5,5), descending:", [f.nth(0,0) for f in g])
print("discriminant (bidegree, nonzeros, min, max, constant):", stats(disc))
print("36*gamma, power basis rows u^0..3, columns v^0..3:")
for f in g:
    print([[36*f.nth(i,j) for j in range(4)] for i in range(4)])

# Look for two fixed rational separating points valid for every width.
def Qminus(p):
    return ((-p*a+b)*(-p)+c)*(-p)+d

def positive(f):
    return f.nth(0,0) > 0 and min(f.coeffs()) > 0

def separators(grid):
    neg = None
    for p in grid:
        f = Qminus(p)
        if neg is None and positive(-f):
            neg = p
        elif neg is not None and positive(f):
            return neg, p

sep = separators(range(1,151)) or separators(S.Rational(i,16) for i in range(1,2401))
print("separators p<q with Q(-p)<0<Q(-q):", sep)
if sep:
    p,q = sep
    for name,f in [("a",a),("-Q(-p)",-Qminus(p)),("Q(-q)",Qminus(q)),("d",d)]:
        print(name, "36-scaled coefficient stats:", stats(36*f))
elif not positive(disc):
    for m in [5,6,7,8,10,15,25,50,100]:
        f = S.Poly(disc.as_expr().subs({u:m-5,v:v+m-5}),v)
        print("m =",m,"roots of discriminant in n-m >= 0:", f.intervals(inf=0),
              "sign at n=m:", S.sign(f.eval(0)))
```
