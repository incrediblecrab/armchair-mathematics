```python
from itertools import product
from functools import cache
from math import comb
import sympy as s

q = s.symbols("q")
Q = s.Poly(q, q, domain=s.ZZ)
one, zero = Q**0, 0*Q

@cache
def gauss(n,k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gauss(n-1,k) + Q**(n-k)*gauss(n-1,k-1)

# Directly from the incidence definitions: Z=(zeta^rev)^sgn,
# K=Z^{-1} zeta^sgn, H*=F Z, F^{-1}=(xZ-zeta^sgn)/(x-1).
# Thus (F^{-1})_{st}=(-1)^e [e+1]_x for e=rho(s,t).
# Keep x^0,x^1,x^2; symmetry determines the whole rank-six H*.
types = sorted((t for t in product(range(3),range(6),range(6))
                if sum(t)<=5), key=sum)
def bracket(f,k):
    return tuple(sum(f[max(0,l-k+1):l+1],zero) for l in range(3))

F = {}
local = {}
for t in types:
    d,a,b = t
    r = sum(t)
    f = [one,zero,zero] if r == 0 else [zero]*3
    for (c,i,j),fu in F.items():
        if c>d or i>a or j>b:
            continue
        e = r-c-i-j
        w = (-1)**(e+1)*gauss(d,c)*gauss(a,i)*gauss(b,j)*Q**((d-c)*(i+j))
        for l,p in enumerate(bracket(fu,e+1)):
            f[l] += w*p
    F[t] = tuple(f)
    # Combine the proper-flat terms of F Z with those of F_{0,top}.
    h0,h1,h2 = [(-1)**(7-r)*p for p in bracket(f,6-r)]
    local[t] = (h0,h1-5*h0,h2-3*h1+5*h0)

def add(D,key,p):
    D[key] = D.get(key,zero) + p

B = [s.prod((Q**i-Q**j for j in range(i)), start=one) for i in range(6)]
basis = [[one]]
for i in range(5):
    old = basis[-1]
    basis.append([a-Q**i*b for a,b in zip([zero]+old,old+[zero])])

# B5*gamma in X=q^m and T=q^(n-m), with Y=q^n=XT.
gs = [{},{},{}]
for (d,a,b),g in local.items():
    scale = B[5].exquo(B[a]*B[b])*gauss(2,d)*Q**((2-d)*(a+b))
    for k in range(3):
        p = scale*g[k]
        for i,u in enumerate(basis[a]):
            for j,v in enumerate(basis[b]):
                add(gs[k],(i+j,j),p*u*v)

def evaluate(g,X,T):
    return sum((p*X**i*T**j for (i,j),p in g.items()),zero)
g23 = [evaluate(g,Q**2,Q).exquo(B[5]) for g in gs]
assert [p.eval(2) for p in g23] == [43008,512824,515554]

D = {}
for g,h,w in [(gs[1],gs[1],1),(gs[0],gs[2],-4)]:
    for (i,j),p in g.items():
        for (k,l),v in h.items():
            add(D,(i+k,j+l),w*p*v)

for m,mvar in [(2,False),(3,False),(4,True)]:
    # T=1+v, X=q^m (fixed) or q^4+u (variable).
    chart = {}
    for (i,j),p in D.items():
        for h in range(i+1 if mvar else 1):
            t = comb(i,h)*Q**(m*(i-h))*p
            for l in range(j+1):
                add(chart,(h,l),comb(j,l)*t)
    chart = {k:p for k,p in chart.items() if not p.is_zero}
    common = chart[0,0]
    for p in chart.values():
        common = common.gcd(p)
    prim = {k:p.exquo(common) for k,p in chart.items()}
    print("chart",m,mvar,"nonzero entries",len(chart),"gcd",s.factor(common.as_expr()),
          "max q-degree before/after gcd",max(p.degree() for p in chart.values()),
          max(p.degree() for p in prim.values()),flush=True)
    for shift in (0,1,2):
        ps = [p.shift(shift) for p in prim.values()]
        coeffs = [c for p in ps for c in p.coeffs()]
        print("  q=z+%d:"%shift,"negative/positive coefficients",
              sum(int(c<0) if isinstance(c,int) else int(bool(c<0)) for c in coeffs),
              sum(int(bool(c>0)) for c in coeffs),
              "min coefficient",min(coeffs),
              "constant chart entry at q=2",prim[0,0].eval(2),flush=True)
        if min(coeffs)>0:
            break

print("Direct-definition H* coefficients at (q,m,n)=(2,2,3):",
      s.Poly(sum(int(p.eval(2))*s.Symbol("x")**k*(1+s.Symbol("x"))**(5-2*k)
                 for k,p in enumerate(g23)),s.Symbol("x")).all_coeffs())
```
