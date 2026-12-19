```python
from sympy.polys.rings import ring
from sympy import ZZ, Matrix, Rational
from fractions import Fraction
from itertools import combinations

# A nonperiodic, full-support approach to the boundary suggested by the search.
# The three good-group totals agree, but all six shoulder weights differ.
R,t = ring("t", ZZ)
A = [[int(4 <= (i-j)%15 <= 11) for j in range(15)] for i in range(15)]
w = [R.zero for _ in A]
for j,(left,right) in zip((0,5,10),((1,2),(3,4),(5,6))):
    w[(j-1)%15],w[(j+1)%15] = left*t**2,right*t**2
    w[j] = t**3+(11-left-right)*t**2
for i,b in zip((2,3,7,8,12,13),range(1,7)):
    w[i] = R(b)
assert all(A[i][j] for i,j in combinations((0,5,10),2))
assert not any(all(A[i][j] for i,j in combinations(C,2))
               for C in combinations(range(15),4))

def Q(v):
    return [sum((w[j]*v[j] for j in range(15) if row[j]),R.zero) for row in A]

deg = Q([1]*15)
N = sum(w)
inc = [x*y for x,y in zip(w,deg)]
P = sum(inc)
T = U = R.zero
for i in range(15):
    for j in range(i,15):
        c = sum((w[k] for k in range(15) if A[i][k] and A[j][k]),R.zero)
        pair = (1 if i==j else 2)*w[i]*w[j]
        T += A[i][j]*pair*c
        U += pair*c*c
E = [sum(inc[(i+j)%15] for j in range(3)) for i in range(15)]
F = [4*N**2*(4*N**2-6*P-6*e)+81*e**2 for e in E]
deficit3 = 2*N**2-3*P

def shiftQ(v):
    q = Q(v)
    return [3*x+N*y for x,y in zip(Q(q),q)]

h = shiftQ([1]*15)
qh = Q(h)
u = sum(wi*hi*qi for wi,hi,qi in zip(w,h,qh))
v = sum(wi*hi**2 for wi,hi in zip(w,h))
L = u**3-T*v**3
D = (U*v**4-u**4)*v**2
C = 9*L**2-(9*P-4*N*N)*D
# C/(9D) is a certified lower bound on 4N²/9 - s+.
# C/(3D*deficit3) is this bound divided by the Turan deficit.
def ratlimit(a,b):
    if not a or a.degree()<b.degree(): return Fraction(0)
    if a.degree()==b.degree(): return Fraction(int(a.LC),int(b.LC))
    return ("diverges",a.degree()-b.degree(),int(a.LC)*int(b.LC)>0)

def translate(p,b):
    # Coefficients in a nonnegative indeterminate z, after t = b+z.
    out = R.zero
    for i in range(p.degree(),-1,-1):
        out = out*(t+b)+p.get((i,),0)
    return out

polys = {"high density":9*P-4*N*N, "Turan deficit":deficit3,
         "untruncated L":L, "D":D, "moment margin":C,
         "margin minus one-third deficit":C-D*deficit3}
polys.update({"minus cut "+str(i):-f for i,f in enumerate(F)})
for b in (1,2,3,4,5,10,20,50,100):
    failures=[]
    for name,p in polys.items():
        z=translate(p,b)
        if z.get((0,),0)<=0 or min(z.values())<0:
            failures.append(name)
    print("t >=",b,": failing coefficient checks",failures)
    if not failures: break

print("N =",N,"; 3 times Turan deficit =",deficit3)
print("trial moment margin / Turan deficit ->",ratlimit(C,3*D*deficit3))
print("trial moment margin / t^4 ->",ratlimit(C,9*D*t**4))

# Exact upper bound for rho from all 15 row ratios of a positive vector.
# Compare each ratio with u/v, before any squaring of rational functions.
g = shiftQ(shiftQ(h))
qg = Q(g)
diff = [ratlimit(x*v-y*u,y*v) for x,y in zip(qg,g)]
print("limits of the 15 Collatz row ratios minus trial Rayleigh bound:",diff)
print("Perron lower bound / t³ ->",ratlimit(u,v*t**3))
print("T/t^9, U/t^12 ->",ratlimit(T,t**9),ratlimit(U,t**12))

for k in sorted({b,100}):
    wk = [int(z.evaluate(t,k)) for z in w]
    nk=sum(wk)
    p=Matrix(A)*Matrix.diag(*wk)
    poly=p.charpoly().as_poly()
    roots=poly.intervals(eps=Rational(1,10**11))
    assert sum(m for _,m in roots)==15
    assert all(lo>0 or hi<=0 for (lo,hi),m in roots)
    bound=Rational(4*nk*nk,9)
    dl=bound-sum(m*hi**2 for (lo,hi),m in roots if lo>0)
    du=bound-sum(m*lo**2 for (lo,hi),m in roots if lo>0)
    td=Rational(int(deficit3.evaluate(t,k)),3)
    print("t =",k,"weights:",wk,"N =",nk,"maximum F =",max(int(f.evaluate(t,k)) for f in F))
    print("floor,ceil of 10^9 times true spectral margin / Turan deficit:",
          (10**9*dl/td).__floor__(),(10**9*du/td).__ceil__(),
          "positive root count:",sum(m for (lo,hi),m in roots if lo>0))
```
