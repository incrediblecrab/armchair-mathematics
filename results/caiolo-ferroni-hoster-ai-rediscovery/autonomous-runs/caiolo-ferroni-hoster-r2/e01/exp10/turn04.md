```python
from functools import cache
from itertools import product
from math import comb
import sympy as s

q = s.symbols("q")
Q = s.Poly(q, q, domain=s.ZZ)
one, zero = Q**0, 0*Q

@cache
def G(n,k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return G(n-1,k) + Q**(n-k)*G(n-1,k-1)

types = sorted((t for t in product(range(3),range(6),range(6))
                if sum(t) <= 5), key=sum)

def mult(t,u):
    d,a,b = t
    c,i,j = u
    if c>d or i>a or j>b:
        return zero
    return G(d,c)*G(a,i)*G(b,j)*Q**((d-c)*(i+j))

def bracket(f,k):
    # First three coefficients of (1+x+...+x^(k-1))f.
    return [sum(f[max(0,l-k+1):l+1], zero) for l in range(3)]

# From the definitions, Z=(zeta^rev)^sgn, K=Z^{-1} zeta^sgn,
# H*=F Z and F^{-1}=(xZ-zeta^sgn)/(x-1).
# The entry of F^{-1} on a rank-e interval is (-1)^e [e+1]_x.
F, local = {}, {}
for t in types:
    r = sum(t)
    f = [one if r == 0 else zero, zero, zero]
    for u,fu in F.items():
        w = mult(t,u)
        if w.is_zero:
            continue
        e = r-sum(u)
        for l,p in enumerate(bracket(fu,e+1)):
            f[l] += (-1)**(e+1)*w*p
    F[t] = f
    # In H*_{0,top}, combine F_{0,top} with the proper-flat terms of F Z.
    h0,h1,h2 = [(-1)**(7-r)*p for p in bracket(f,6-r)]
    local[t] = (h0, h1-5*h0, h2-3*h1+5*h0)

g23 = [sum((mult((2,2,3),t)*g[k] for t,g in local.items()),zero)
       for k in range(3)]
a,b,c = [int(p.eval(2)) for p in g23]
assert (a,b,c,b*b-4*a*c) == (43008,512824,515554,174296669248)
print("Independent H* coefficients, ascending, q=2,m=2,n=3:",
      [a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a], flush=True)

def add(D,key,p):
    D[key] = D.get(key,zero) + p

# Express B5*gamma in X=q^m and T=q^(n-m), assuming m<=n.
# B_i=|GL_i(q)|. The product below is exactly B5/(B_i B_j).
basis = [[one]]
for i in range(5):
    old = basis[-1]
    basis.append([a-Q**i*b for a,b in zip([zero]+old,old+[zero])])
gs = [{},{},{}]
for (d,i,j),g in local.items():
    scale = Q**(10-comb(i,2)-comb(j,2))*G(i+j,i)
    for k in range(i+j+1,6):
        scale *= Q**k-one
    scale *= G(2,d)*Q**((2-d)*(i+j))
    for k in range(3):
        p = scale*g[k]
        for h,xh in enumerate(basis[i]):
            for l,yl in enumerate(basis[j]):
                add(gs[k],(h+l,l),p*xh*yl)

B5 = Q**10
for k in range(1,6):
    B5 *= Q**k-one
for g,expected in zip(gs,g23):
    assert sum((p*Q**(2*i+j) for (i,j),p in g.items()),zero) == B5*expected

D = {}
for g,h,w in [(gs[1],gs[1],1),(gs[0],gs[2],-4)]:
    for (i,j),p in g.items():
        for (k,l),v in h.items():
            add(D,(i+k,j+l),w*p*v)

for m,mvar in [(2,False),(3,False),(4,True)]:
    # T=1+v. For the last chart X=q^4+u, otherwise X=q^m.
    chart = {}
    for (i,j),p in D.items():
        for h in range(i+1 if mvar else 1):
            t = comb(i,h)*Q**(m*(i-h))*p
            for l in range(j+1):
                add(chart,(h,l),comb(j,l)*t)
    chart = {key:p for key,p in chart.items() if not p.is_zero}
    common = chart[0,0]
    for p in chart.values():
        common = common.gcd(p)
    prim = {key:p.exquo(common) for key,p in chart.items()}
    print("Chart m =",m,"variable =",mvar,"nonzero (u,v)-entries =",len(chart),
          "gcd =",s.factor(common.as_expr()),
          "max q-degree before/after gcd =",
          max(p.degree() for p in chart.values()),max(p.degree() for p in prim.values()),
          flush=True)
    for shift in (0,1,2):
        cs = [int(c) for p in prim.values() for c in p.shift(shift).coeffs()]
        print("  q=z+%d: negative, positive, minimum nonzero coefficient ="%shift,
              sum(c<0 for c in cs),sum(c>0 for c in cs),min(cs),flush=True)
        if min(cs)>0:
            break
    print("  gcd at 2, primitive constant at (q,u,v)=(2,0,0) =",
          common.eval(2),prim[0,0].eval(2),flush=True)
```
