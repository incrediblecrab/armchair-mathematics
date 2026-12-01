```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction
from collections import Counter

N = ({1, 2}, {2, 3, 4}, {1, 4, 5}, {3, 5, 6, 7})
d = tuple(map(len, N))
deg = tuple(k-1 for k in d)
zero = (0,)*4
def box(bounds):
    return product(*(range(k+1) for k in bounds))

cuts = [(len(set().union(*(N[i] for i in range(4) if mask >> i & 1))),
         tuple(i for i in range(4) if not (mask >> i & 1))) for mask in range(16)]
@cache
def rank(a):
    return min(n + sum(a[i] for i in outside) for n, outside in cuts)

# Coordinate d[i] denotes a full class, irrespective of its actual size.
F = sorted((a for a in box(d)
            if all(a[i] == d[i] or rank(a[:i]+(a[i]+1,)+a[i+1:]) > rank(a)
                   for i in range(4))), key=lambda a: -rank(a))
assert F[0] == d and F[-1] == zero and rank(d) == 7
edges = []
for k, a in enumerate(F):
    row = []
    for l, b in enumerate(F[:k]):
        if all(v <= w for v, w in zip(a,b)):
            j = rank(b)-rank(a)
            assert j > 0
            choices = tuple((i,a[i],b[i]-a[i]) for i in range(4) if a[i] < b[i] < d[i])
            row.append((l,j,choices))
    edges.append(row)
print("Flat types by rank:", sorted(Counter(map(rank,F)).items()))

@cache
def direct(u):
    m = tuple(v+w for v,w in zip(d,u))
    H = [(1,)]
    conv = {}
    for k in range(1,len(F)):
        n = 7-rank(F[k])
        h = [0]*n+[(-1)**n]
        for l,j,choices in edges[k]:
            if (l,j) not in conv:
                v = H[l]
                conv[l,j] = tuple((-1)**(j+1)*sum(v[max(0,i-j):i+1])
                                  for i in range(len(v)+j))
            weight = prod(comb(m[i]-v,inc) for i,v,inc in choices)
            for i,c in enumerate(conv[l,j]):
                h[i] += weight*c
        assert h.pop() == 0 and h == h[::-1]
        H.append(tuple(h))
    h = H[-1]
    g = []
    for i in range(4):
        g.append(h[i]-sum(c*comb(6-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g),h

def disc(g):
    a,b,c,e = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*e - 27*a*a*e*e + 18*a*b*c*e
def ratio(g):
    return Fraction(disc(g),(g[1]*g[2])**2)
def sizes(u):
    return tuple(v+w for v,w in zip(d,u))

grid = list(product((0,3,31),repeat=4))
coarse = sorted((ratio(direct(u)[0]),u) for u in grid)
print("Grid positive discriminants:",sum(R>0 for R,u in coarse),"of",len(coarse))
for label,(R,u) in (("minimum",coarse[0]),("maximum",coarse[-1])):
    g,h = direct(u)
    print("Grid",label,"m",sizes(u),"Gamma",g,"H*",h,"D",disc(g),"ratio",R,float(R))
print("Minimum attained at:",[sizes(u) for R,u in coarse if R==coarse[0][0]])

# Tensor forward differences: coefficients in the product binomial basis in u.
def newton(table,bounds):
    for axis in range(4):
        old = table
        table = {}
        for j in box(bounds):
            v = [0]*len(old[j])
            for k in range(j[axis]+1):
                key = j[:axis]+(k,)+j[axis+1:]
                c = (-1)**(j[axis]-k)*comb(j[axis],k)
                for i,x in enumerate(old[key]):
                    v[i] += c*x
            table[j] = tuple(v)
    return table

G = newton({u:direct(u)[0] for u in box(deg)},deg)
terms = [(j,v) for j,v in G.items() if any(v)]
@cache
def evaluate(u):
    ch = [[comb(n,j) for j in range(k+1)] for n,k in zip(u,deg)]
    result = [0]*4
    for (i,j,k,l),v in terms:
        w = ch[0][i]*ch[1][j]*ch[2][k]*ch[3][l]
        for s in range(4):
            result[s] += w*v[s]
    return tuple(result)
assert all(evaluate(u)==direct(u)[0] for u in grid)
print("Gamma Newton coefficient ranges:",[(min(v[i] for v in G.values()),max(v[i] for v in G.values())) for i in range(4)])
print("Gamma constant at minimal sizes:",G[zero])

u0 = coarse[0][1]
near = list(product(*(range(max(0,v-3),v+4) for v in u0)))
rr,u = min((ratio(evaluate(u)),u) for u in near)
assert direct(u)[0] == evaluate(u)
print("Refinement:",len(near),"minimum m",sizes(u),"ratio",rr,float(rr),"Gamma",evaluate(u))
for s in (1,2,8,64,1024):
    u = tuple(s*v for v in u0)
    z = ratio(evaluate(u))
    print("Grid minimizer ray scale",s,"ratio",z,float(z))

# Look for two rational arguments separating all three roots for every class size.
sep = {1:[], -1:[]}
for t in sorted({Fraction(p,q) for p in range(1,17) for q in range(1,17)}):
    p,q = t.numerator,t.denominator
    vals = [a*q**3-b*p*q*q+c*p*p*q-e*p**3 for a,b,c,e in G.values()]
    at0 = sum(G[zero][i]*(-p)**i*q**(3-i) for i in range(4))
    if min(vals)>=0 and at0>0:
        sep[1].append((t,min(vals),max(vals),at0))
    if max(vals)<=0 and at0<0:
        sep[-1].append((t,min(vals),max(vals),at0))
pairs = [(max(s[0].numerator,s[0].denominator,t[0].numerator,t[0].denominator),
          sum((s[0].numerator,s[0].denominator,t[0].numerator,t[0].denominator)),s,t)
         for s in sep[-1] for t in sep[1] if s[0]<t[0]]
print("Uniform separators (positive magnitudes; evaluate at negatives):",min(pairs)[2:] if pairs else None)

# D and B=(bc)^2 have separate degrees at most 4*deg.
Ddeg = tuple(4*k for k in deg)
def DB(u):
    g = evaluate(u)
    return disc(g),(g[1]*g[2])**2
C = newton({u:DB(u) for u in box(Ddeg)},Ddeg)
print("D,B at origin:",C[zero])
for i,name in enumerate(("D","B")):
    vals=[v[i] for v in C.values()]
    print(name,"Newton coefficients: negative/zero/positive",
          (sum(x<0 for x in vals),sum(x==0 for x in vals),sum(x>0 for x in vals)),
          "smallest positive",min((x for x in vals if x>0),default=None))
if all(b>=0 and (b>0 or a>=0) for a,b in C.values()):
    lo,j = min((Fraction(a,b),j) for j,(a,b) in C.items() if b>0)
    print("Uniform normalized discriminant lower bound:",lo,float(lo),"active index",j)
    p,q = lo.numerator,lo.denominator
    slack = [q*a-p*b for a,b in C.values()]
    print("qD-pB Newton certificate: negative/zero/positive",
          sum(v<0 for v in slack),sum(v==0 for v in slack),sum(v>0 for v in slack))
```

