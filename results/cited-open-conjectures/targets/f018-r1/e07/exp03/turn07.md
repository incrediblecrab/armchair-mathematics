```python
from math import comb, factorial
from fractions import Fraction
from itertools import pairwise
import sympy as sp

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def diff(v):
    v=list(v)
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in pairwise(v)]
    return out

# At the original weight, allow independent extra powers n,m of 38,46.
# In height coordinates the targets are (1+s,2,5+s,9,5+n,5-s).
# k counts 36/46 copies using height 4; i of these are 46.
# The two terms in Y correspond to whether the sole 68 uses height 5.
def pairrow(n,m):
    ans=[]
    for s,gamma in zip((-1,0,1),(6,6,1)):
        tot=0
        for k in range(8):
            X=sum(B(4,k-i)*B(5+m,i)*B(7-i,3+s) for i in range(k+1))
            Y=(B(n+5,2)*B(n+3,7-k)*B(k+1,5-s)
               +B(n+5,3)*B(n+2,7-k)*B(k,4-s))
            tot+=X*Y
        ans.append(gamma*tot)
    return tuple(ans)
assert pairrow(0,0)==(1444800,3066600,359000)
assert pairrow(1,1)==(7454160,15741600,1907500)
assert pairrow(2,4)==(86369976,142231740,14153300)

# Derive actual bidegrees inside a safe box (10,7); check Newton
# coefficients of both products, not just determinant values on the grid.
def mixed(grid):
    return list(zip(*(diff(col) for col in zip(*(diff(r) for r in grid)))))
co=[]
for s in range(3):
    W=mixed([[pairrow(n,m)[s] for m in range(8)] for n in range(11)])
    inds=[(i,j) for i,line in enumerate(W) for j,c in enumerate(line) if c]
    co.append(tuple(map(max,zip(*inds))))
print("component bidegrees:",co)
a,b=(max(2*co[1][k],co[0][k]+co[2][k]) for k in (0,1))
grid=[[pairrow(n,m) for m in range(b+1)] for n in range(a+1)]
U=mixed([[c*c for l,c,r in line] for line in grid])
V=mixed([[l*r for l,c,r in line] for line in grid])
assert min(min(row) for row in U+V)>=0
rat,i,j=min((Fraction(c,V[i][j]),i,j) for i,line in enumerate(U)
            for j,c in enumerate(line) if V[i][j])
print("pair coefficientwise sharp bound, index, coefficients:",rat,(i,j),U[i][j],V[i][j])
cert=[c-10*V[i][j] for i,line in enumerate(U) for j,c in enumerate(line)]
print("Newton coefficients of M^2-10LR: positive, zero, negative, constant:",
      sum(x>0 for x in cert),cert.count(0),sum(x<0 for x in cert),cert[0])

# Give a small reproducible univariate certificate for the requested ray.
N=sp.Symbol("N")
def pol(values):
    out=sp.Poly(0,N,domain=sp.QQ)
    p=sp.Poly(1,N,domain=sp.QQ)
    for i,c in enumerate(diff(values)):
        out+=p.mul_ground(c)
        p=(p*sp.Poly(N-i,N)).mul_ground(sp.Rational(1,i+1))
    return out
l,c,r=[pol([pairrow(n,n*n)[s] for n in range(1+co[s][0]+2*co[s][1])])
       for s in range(3)]
d=c*c-l*r
content,fac=sp.factor_list(d)
print("D factorization (descending coefficient lists; multiplicities):",content,
      [(f.all_coeffs(),m) for f,m in fac])
print("exact root isolators:",d.intervals(eps=sp.Rational(1,100)))
gap=c*c-10*l*r
print("first ray: degrees of D, M^2-10LR, signs of ordinary gap coefficients:",
      d.degree(),gap.degree(),sorted(set(sp.sign(v) for v in gap.all_coeffs())))
# Decide also if the first-ray ratio decreases to its limit.
P,Q=c*c,l*r
inc=P*Q.shift(1)-P.shift(1)*Q
newton=diff([inc.eval(i) for i in range(inc.degree()+1)])
print("ratio(N)-ratio(N+1) cross-product: degree, negative Newton entries, constant:",
      inc.degree(),sum(t<0 for t in newton),newton[0])

# Is the previously certified 20/3 bound for ALL SIX independent powers
# at this same weight sharp? Try +N on 18 and +N^2 on 46 and 68.
# The chain prefix has degree 2. In (k,g,t) the remaining degree is
# <= 2*min(k,4-s)+(10-k-t)+2*t <= 17-s, since t<=3.
def sharprow(n):
    A=2+n
    ans=[]
    for s in (-1,0,1):
        tot=0
        for k in range(8):
            X=sum(B(7-k,3+s-g)*B(4,g)*B(9+n*n-g,k-g) for g in range(4+s))
            Y=sum(B(5+n,10-k-t)*B(10-k-t,7-k)*B(1+n*n,t)*B(k+t,4-s+t)
                  for t in range(4))
            tot+=X*Y
        ans.append(B(A,1+s)*B(A+1-s,1-s)*tot)
    return tuple(ans)
qs=[pol([sharprow(n)[s] for n in range(21)]) for s in range(3)]
for n in (21,25,100):
    assert sharprow(n)==tuple(q.eval(n) for q in qs)
print("20/3 sharpness ray: first two triples",sharprow(0),sharprow(1))
print("component degrees and leading ordinary coefficients:",[(q.degree(),q.LC()) for q in qs])
print("limiting ratio:",qs[1].LC()**2/(qs[0].LC()*qs[2].LC()))
```
