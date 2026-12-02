```python
from math import comb
import sympy as sp

# Can a finite (q,m) escape the two-scale limit? Certify the same family
# on the entire integer quadrant using exact quartic Hermite minors.
a,b,c,d,e,t = sp.symbols("a b c d e t")
f = a*t**4+b*t**3+c*t**2+d*t+e
# Power sums for the monic polynomial a^3 f(t/a), through order 4.
p = [4, -b, b*b-2*a*c, -b**3+3*a*b*c-3*a*a*d,
     b**4-4*a*b*b*c+2*a*a*c*c+4*a*a*b*d-4*a**3*e]
h2 = sp.expand(4*p[2]-p[1]**2)
h3 = sp.cancel(sp.Matrix(3,3,lambda i,j:p[i+j]).det()/a**2)
disc = sp.discriminant(f,t)
invariants = sp.lambdify((a,b,c,d,e), [a,h2,h3,disc], "math", cse=True)

# Theorem 4.9: weight of each flag count in each gamma coefficient.
W = [[0]*5 for _ in range(256)]
for S in range(128):
    if S & (S << 1):
        continue
    U = 255 ^ S
    T = U
    while True:
        W[T][S.bit_count()] += (-1)**((U ^ T).bit_count())
        if not T:
            break
        T = (T-1) & U

def gamma_columns(q):
    g = [[0]*10 for _ in range(10)]
    for n in range(10):
        g[n][0] = g[n][n] = 1
        for k in range(1,n):
            g[n][k] = g[n-1][k-1] + q**k*g[n-1][k]
    fixed = [[1]]
    cols = [[0]*9 for _ in range(5)]
    for T in range(256):
        k = T.bit_length()
        if T:
            prev = T ^ (1 << (k-1))
            h = prev.bit_length()
            fixed.append([
                sum(comb(B,C)*g[k-B][h-C]*fixed[prev][C]
                    for C in range(min(B,h)+1))
                for B in range(k+1)])
        for B,w in enumerate(fixed[T]):
            v = g[9][k-B]*w
            for j,u in enumerate(W[T]):
                cols[j][B] += u*v
    return cols

def evaluate(cols,m):
    return [sum(v*comb(m,k) for k,v in enumerate(row) if k<=m)
            for row in cols]

assert evaluate(gamma_columns(5),70) == [
    703989874899744290172199395,15096845724316838907424459180,
    44217926991962783545340631825,22955410333612228198619189420,
    1166270576922220062277340235]

# Each flag has Boolean degree <=8 and q-degree <=36: a projected
# subspace flag has degree sum_{i<j} d_i d_j <= binom(9,2), including
# the last dimension increment up to 9. The invariants are homogeneous
# of respective degrees 1,2,4,6 in the five gamma coefficients.
degs = (1,2,4,6)
tables = [[] for _ in degs]
mc = [[comb(m,k) if k<=m else 0 for k in range(9)] for m in range(49)]
for q in range(2,219):
    cols = gamma_columns(q)
    rows = [[] for _ in degs]
    for m,bb in enumerate(mc):
        vals = [sum(x*y for x,y in zip(row,bb)) for row in cols]
        iv = invariants(*vals[::-1])
        for i,k in enumerate(degs):
            if q-2<=36*k and m<=8*k:
                rows[i].append(iv[i])
    for i,k in enumerate(degs):
        if rows[i]:
            tables[i].append(rows[i])

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

def shift_axis(C,axis):
    if axis == 1:
        return [[a+b for a,b in zip(row,row[1:]+[0])] for row in C]
    return [[a+b for a,b in zip(row,nxt)]
            for row,nxt in zip(C,C[1:]+[[0]*len(C[0])])]

def positive(C):
    return C[0][0]>0 and all(x>=0 for row in C for x in row)

def certify(C,u,v):
    # Split off u integer q-rows and v integer m-columns, with the
    # shifted quadrant remaining. Every region gets a Newton certificate.
    for _ in range(u):
        strip = [C[0][:]]
        for j in range(v):
            if strip[0][0]<=0:
                return False
            strip = shift_axis(strip,1)
        if not positive(strip):
            return False
        C = shift_axis(C,0)
    for _ in range(v):
        if not positive([[row[0]] for row in C]):
            return False
        C = shift_axis(C,1)
    return positive(C)

for label,table in zip(("leading quartic coefficient","Hermite 2","Hermite 3","discriminant"),tables):
    # C[i][j] multiplies binom(q-2,i)*binom(m,j), so signs certify
    # integer parameters, without assuming positivity between integers.
    cols = [differences(list(v)) for v in zip(*[differences(r) for r in table])]
    C = [list(v) for v in zip(*cols)]
    neg = [(i,j) for i,row in enumerate(C) for j,x in enumerate(row) if x<0]
    print(label, "grid", (len(C),len(C[0])), "constant", C[0][0],
          "nonzero", sum(x!=0 for row in C for x in row),
          "negative count",len(neg), "first negative indices",neg[:3])
    for u,v in ((0,0),(0,1),(1,0),(0,4),(2,2),(4,8),(8,16),(16,32)):
        if certify(C,u,v):
            print("  strict positivity certified for all integer q>=2, m>=0; strip widths",u,v)
            break
    else:
        print("  inconclusive, not a root deficit")
```
