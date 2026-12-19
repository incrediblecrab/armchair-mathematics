```python
from fractions import Fraction as F
from sympy import symbols, Poly, expand

# Refine the ordinary Hall test: compare the desired right tilt B with
# the *actual* right tilt induced by A, not the worst individual edge.
# Conditional on sigma, its Plancherel child tau has probability
# f(tau)/(b*f(sigma)). Write I(sigma)=E[A(tau)|sigma]/B(sigma).
def children(t):
    for i,x in enumerate(t):
        if not i or t[i-1]>x:
            yield t[:i]+(x+1,)+t[i+1:]
    yield t+(1,)

def removals(t):
    for i,x in enumerate(t):
        if i+1==len(t) or x>t[i+1]:
            yield x-i-1, t[:i]+((x-1,) if x>1 else ())+t[i+1:]

def tilt(t,k):
    v=F(1)
    for i,x in enumerate(t,1):
        v*=F(k+i-x,k+i)
    return v*v

rows=[{():1}]
for b in range(1,19):
    row={}
    for s,a in rows[-1].items():
        for t in children(s):
            row[t]=row.get(t,0)+a
    rows.append(row)

# With z=k+1, the transition content Cauchy transform G of sigma obeys
# 1/G(z)=z-S, S=sum_y nu_y/(z-y), nu_y=(b-1)*f(sigma-y)/f(sigma).
# The hook product for I is (1-2G-G')/(z*G)^2, hence the formula below.
# Each reciprocal 1/(z-y) lies between the column and row values.
# ((k-S)^2+T) decreases in each reciprocal when k-S > max 1/(z-y),
# since T=sum_y nu_y/(z-y)^2. This holds for k>=b>=3.
def exact_I(s,b,k):
    z=k+1
    S=T=F(0)
    for y,p in removals(s):
        nu=F((b-1)*rows[b-2][p],rows[b-1][s])
        S+=nu/(z-y)
        T+=nu/(z-y)**2
    return ((k-S)**2+T)/z**2

def extreme(b,k,w):
    return F((k*w-b+1)**2+b-1,((k+1)*w)**2)

def test(b,k):
    r=F((k+1-b)*(k+b),k*(k+1))**2
    eta=extreme(b,k,k+b-1)/extreme(b,k,k-b+3)
    return (2*b-3)*(eta-1)<=4*r

count=layers=0
for b in range(3,19):
    for k in sorted({b,b+1,(11*b+5)//6,2*b,4*b}):
        A={t:tilt(t,k) for t in rows[b]}
        I={}
        for s,f in rows[b-1].items():
            I[s]=sum(rows[b][t]*A[t] for t in children(s))/(b*f*tilt(s,k+1))
            assert I[s]==exact_I(s,b,k)
            count+=1
        assert min(I.values())==I[(b-1,)]==extreme(b,k,k-b+3)
        assert max(I.values())==I[(1,)*(b-1)]==extreme(b,k,k+b-1)
        layers+=1
print("induced-tilt identities and exact row/column extrema layers:",count,layers)

# Substitution certifies the odds comparison over entire cones, not just
# at sampled widths. For k=(p*b+v)/q, multiply by q^10 to clear denominators.
u,v=symbols("u v")
def cone(p,q):
    b=3+u
    k=(p*b+v)/q
    a,c=k+b-1,k-b+3
    ea=(k*a-b+1)**2+b-1
    ec=(k*c-b+1)**2+b-1
    gap=4*((k+1-b)*(k+b))**2*ec*a*a-(2*b-3)*(k*(k+1))**2*(ea*c*c-ec*a*a)
    pol=Poly(expand(q**10*gap),u,v)
    assert all(x.is_Integer for x in pol.coeffs())
    return len(pol.terms()),min(pol.coeffs()),pol.coeff_monomial(u**10)
for p,q in ((2,1),(11,6),(20,11),(9,5)):
    print("cone k/b >=",F(p,q),"(terms,min coefficient,leading pure u):",
          cone(p,q),flush=True)

for b in (3,4,8,16,24,32,64,128,256,520,1000,10000):
    lo,hi=b-1,2*b
    assert test(b,hi)
    while hi-lo>1:
        m=(lo+hi)//2
        if test(b,m): hi=m
        else: lo=m
    assert test(b,hi) and (hi==b or not test(b,hi-1))
    print("deficit, passing width adjacent to failure or boundary:",b,hi)
```
