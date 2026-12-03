```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import sympy as sp

s = sp.symbols("s")
core = ((13,12,11,9,8,7,6,5,4,3,2),(7,3,2))

def strip(E,N):
    C,R = N+15,N+15+E
    rows = [(R-1,R)]*N + [(C-1,R)]*2
    return (tuple(r-i+1 for i,(_,r) in enumerate(rows,1))+core[0],
            tuple(l-i for i,(l,_) in enumerate(rows,1))+core[1])

def signed_cofactors(lam,mu):
    k,m = len(lam),len(mu)
    h = k-m
    n = h-1+h%2
    T = [[0]*n for _ in range(n)]
    pref = [0]*(h-1)
    for u in reversed(range(h-1)):
        B = [comb(L-1+u+i-(h-2),L-1) for i,L in enumerate(lam[m+1:])]
        for i in range(h-1):
            for j in range(i+1,h-1):
                T[i][j] += pref[i]*B[j]-pref[j]*B[i]
        pref = [a+b for a,b in zip(pref,B)]
    if h%2:
        for i in range(h-1):
            T[i][-1] = pref[i]

    @lru_cache(None)
    def pf(S):
        if not S:
            return 1
        return sum((-1)**(r-1)*T[S[0]][S[r]]*pf(S[1:r]+S[r+1:])
                   for r in range(1,len(S)))
    # Absorb the common (-1)^m from the first sink into these cofactors.
    cs = [(-1)**i * pf(tuple(j for j in range(n) if j!=i)) for i in range(n)]
    a = [0]*(m+1)+cs[:h-1]
    for i in reversed(range(m)):
        a[i+1] = -sum(a[j]*comb(lam[j]-mu[i]+j-i-1,j-i-1)
                      for j in range(i+2,k) if a[j] and lam[j]>=mu[i])
    return a,cs[-1] if h%2 else 0

def f(B,r):
    # [z^r] (1+z)^B/(1+(1-s)z).
    assert min(B,r)>=0
    return sum(comb(B,i)*(s-1)**(r-i) for i in range(min(B,r)+1))

def kernel_tail(E,N):
    lam,mu = strip(E,N)
    m,L = len(mu),lam[0]
    A = L-1-m
    a,dummy = signed_cofactors(lam,mu)
    tail = dummy
    for j in range(N+2,len(lam)):
        v = lam[j]
        B = v-1+j-m
        tail += a[j]*(f(B,v)+s*f(B,v-1))
    # For 1 <= j <= N+1 the jth prefix summand in the kernel is
    # P*(2s-1)*s^A*(1-s)^(m-j), by the common top endpoint.
    P = a[N+1]*(-1)**(m-N-1)
    assert all(v==L-j and a[j]*(-1)**(m-j)==P
               for j,v in enumerate(lam[1:N+2],1))
    return m,A,P,sp.Poly(tail,s)

def beta(u,v):
    return Fraction(factorial(u)*factorial(v),factorial(u+v+1))

def integrate_kernel(E,N):
    m,A,P,tail = kernel_tail(E,N)
    val = sum(int(c)*beta(m+j[0],A) for j,c in tail.terms())
    for i in range(1,N+2):
        u,v = m+A,A+m-i
        val += P*beta(u,v)*Fraction(u-v,u+v+2)
    return val

# Exact moment factorization used here:
# (log(1+u)+log(1+v))/(u+v+uv)
# = integral_0^1 ds/((1+s*u)*(1+(1-s)*v)).
# This turns the derivative of the discrete sum of a product of two
# binomial polynomials into the integral of a product of their f's.
controls = {(4,3):Fraction(56963219153,554093421106024800),
            (8,6):Fraction(811751098241,1109792964358363685400),
            (16,2):Fraction(352437282406063,1374728935003281706408560),
            (2,16):Fraction(225601031971031,328407467806339518753156)}
m,A,P,H = kernel_tail(4,3)
for p,z in controls.items():
    mm,AA,PP,HH = kernel_tail(*p)
    assert (mm,AA,PP,HH)==(p[1]+5,p[0]+9,P,H)
    assert integrate_kernel(*p)==z
print("Four controls matched. Prefix multiplier",P,"fixed tail",sp.factor(H.as_expr()))
# Unnormalized Bernstein coefficients in s^i(1-s)^(n-i).
def bern(poly,n):
    b = [int(poly.nth(i)) for i in range(n+1)]
    return [sum(b[i]*comb(n-i,r-i) for i in range(r+1)) for r in range(n+1)]

for n in [H.degree(),H.degree()+5,H.degree()+20]:
    b = bern(H,n)
    print("degree",n,"min",min(b),"negative indices",[i for i,x in enumerate(b) if x<0],
          "Bernstein coefficients" if n==H.degree() else "",
          b if n==H.degree() else "")
# If P < 0, bound the adverse prefix integral using the sum of the
# geometric progression, s^A <= s^10 for E >= 1, and 2s-1 <= 1.
if P < 0:
    lower = sp.Poly(H.as_expr()+P*s**9*(1-s)**4,s)
    print("lower bound",sp.factor(lower.as_expr()),"Bernstein",bern(lower,lower.degree()))
print("outside grid",[(p,integrate_kernel(*p)) for p in [(1,100),(100,1),(100,100)]])
```
