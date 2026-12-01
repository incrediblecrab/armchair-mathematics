```python
from functools import cache
from math import comb, prod
import numpy as np
from sympy import ZZ
from sympy.polys.rings import ring

R, q, X, Y = ring("q,X,Y", ZZ)
one, zero = R.one, R.zero

@cache
def G(n,k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return G(n-1,k-1) + q**k * G(n-1,k)

def product(seq):
    return prod(seq,start=one)

F = {}
for r in range(6):
    for h in range(min(r,2)+1):
        for i in range(r-h+1):
            j = r-h-i
            f = [one if r == 0 else zero, zero, zero]
            for (d,u,v),fu in F.items():
                g = r-d-u-v
                if g <= 0 or d>h or u>i or v>j:
                    continue
                w = (-1)**(g+1)*G(h,d)*G(i,u)*G(j,v)*q**((h-d)*(u+v))
                for k in range(3):
                    f[k] += w*sum(fu[max(0,k-g):k+1], zero)
            F[h,i,j] = f

# E times each top-flat count is polynomial in q, X=q^a, Y=q^b.
E = q**10 * product(q**s-1 for s in range(1,6))
P = [zero]*3
for (d,u,v),fu in F.items():
    g = 6-d-u-v
    c = [(-1)**(g+1)*sum(fu[max(0,k-g+1):k+1],zero) for k in range(3)]
    A = c[0]
    B = c[1]-5*A
    C = c[2]-10*A-3*B
    w = (G(2,d)*q**((2-d)*(u+v)+10-comb(u,2)-comb(v,2))*G(u+v,u)
         * product(q**s-1 for s in range(u+v+1,6))
         * product(X-q**s for s in range(u))
         * product(Y-q**s for s in range(v)))
    for k,t in enumerate((A,B,C)):
        P[k] += w*t

def eval2(p):
    return sum(int(c)*2**(k+2*i+2*j) for (k,i,j),c in p.items())

assert [eval2(p) for p in P] == [eval2(E)*n for n in (2048,24712,25614)]
D = P[1]**2 - 4*P[0]*P[2]
assert eval2(D) == eval2(E)**2 * 400853056
terms = [(k,i+j,j,int(c)) for (k,i,j),c in D.items()]
print("E^2 Delta: monomials, q-degree, total X,Y-degree:",
      len(terms),max(k for k,m,n,c in terms),max(m for k,m,n,c in terms),flush=True)

# For fixed a or a>=A, and fixed b-a or b-a>=K, put
# X=q^A*S, Y=q^(A+K)*S*T. Fixed directions use S=1 or T=1;
# free directions use S=1+s or T=1+t. Finally substitute q=2+z.
@cache
def cert(A,K,free_a,free_gap):
    L = max(k+A*m+K*n for k,m,n,c in terms)
    raw = np.zeros((11 if free_a else 1,11 if free_gap else 1,L+1),dtype=object)
    for k,m,n,c in terms:
        raw[m if free_a else 0,n if free_gap else 0,k+A*m+K*n] += c
    for axis,shift in ((0,1),(1,1),(2,2)):
        t = np.moveaxis(raw,axis,0)
        deg = len(t)-1
        for ell in reversed(range(deg)):
            t[ell:deg] += shift*t[ell+1:deg+1]
    return (int(np.count_nonzero(raw<0)), int(np.count_nonzero(raw)),
            int(raw[0,0,0]))

def positive(result):
    neg,nonzero,constant = result
    return neg == 0 and constant > 0

def row(A,free_a):
    for K in range(16):
        res = cert(A,K,free_a,True)
        if positive(res):
            print("CERT a",">=" if free_a else "=",A,
                  "; fixed gaps 0 through",K-1,"plus all gaps >=",K,
                  "; tail (negative count, nonzero count, corner value)",res,flush=True)
            return True
        if not positive(cert(A,K,free_a,False)):
            print("coefficient test inconclusive: a",">=" if free_a else "=",A,
                  "fixed gap",K,flush=True)
            return False
    return False

fixed_ok = True
for A in range(2,13):
    if row(A,True):
        print("Entire family certified:",fixed_ok,flush=True)
        break
    fixed_ok = row(A,False) and fixed_ok
else:
    print("No full two-direction tail certificate found.",flush=True)
```
