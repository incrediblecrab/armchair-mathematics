```python
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, prod
from sympy import ZZ, Poly, Symbol, cyclotomic_poly, divisors
from sympy.polys.rings import ring

R,t,u,v = ring("t,u,v", ZZ)
X = Symbol("X")
ONE = (R.one, Counter())

@cache
def factor(f):
    a,b,c,h = f
    z = t**a*u**b*v**c
    if h == 1:
        return 1-z
    return sum(int(y)*z**i[0] for i,y in Poly(cyclotomic_poly(h,X),X).terms())

def multiply_factors(p,D):
    for f,h in D.items():
        p *= factor(f)**h
    return p

def reduce_fraction(p,D):
    if not p:
        return R.zero,Counter()
    E = D.copy()
    for f,h in D.items():
        for _ in range(h):
            q,r = p.div(factor(f))
            if r:
                break
            p = q
            E[f] -= 1
    return p,+E

def add(terms):
    D = Counter()
    for p,E in terms:
        D |= E
    return reduce_fraction(sum((multiply_factors(p,D-E) for p,E in terms),R.zero),D)

def times(A,B):
    p,D = A
    q,E = B
    return reduce_fraction(p*q,D+E)

def dominates(f,e):
    return sum(f)==sum(e) and all(sum(f[:j])>=sum(e[:j]) for j in range(1,len(f)))

def verify(m,stable=False):
    # For the generic chamber, represent each coordinate at m=20 and
    # track its slope in m. The variable u represents t^(m-4).
    assert not stable or m == 20
    lower = 8
    slope = lambda i: int(i<2)
    states = []
    for x,y,z in product(range(3),range(2),range(2)):
        e = (m+3-x,m+x-y,1+y-z,z)
        if stable:
            assert e[1]-e[2] >= m-lower
        if all(a>=b for a,b in zip(e,e[1:])):
            states.append(e)
    states.sort(reverse=True)
    assert len(states)==(7 if m==2 else 8)

    @cache
    def step(f,g,w):
        # Horizontal-strip branching for P_f(x;t,v) or P_f(x;t,0).
        C = Counter()
        for i in range(len(g)):
            for j in range(i,len(g)):
                for l in range(f[i]-g[i]):
                    a = g[i]-g[j]+l
                    b = g[i]-f[j+1]+l
                    d = j-i
                    sa = slope(i)-slope(j)
                    sb = slope(i)-slope(j+1)
                    for n,s,c,sign in ((a,sa,d+1,1),(b+1,sb,d,1),
                                       (a+1,sa,d,-1),(b,sb,d+1,-1)):
                        if not w and c:
                            continue
                        s = s if stable else 0
                        a0 = n-(m-4)*s
                        assert a0>=0
                        h = gcd(gcd(a0,s),c)
                        assert h>0
                        for h1 in divisors(h):
                            C[a0//h,s//h,c//h,h1] += sign
        return multiply_factors(R.one,+C),-C

    @cache
    def M(f,e,w):
        if not dominates(f,e):
            return R.zero,Counter()
        if f==e or len(f)==1:
            return ONE
        if len(f)==2:
            gs = [(e[0],)]
        else:
            r = e[-1]-f[-1]
            gs = []
            for ds in product(range(r+1),repeat=len(f)-1):
                if sum(ds)!=r:
                    continue
                gaps = [f[i]-f[i+1]-d for i,d in enumerate(ds)]
                if stable:
                    # Only this interlacing inequality depends on m;
                    # it holds throughout the chamber, even before pruning.
                    assert gaps[1]>=m-lower
                if min(gaps)>=0:
                    gs.append(tuple(a-d for a,d in zip(f,ds)))
        # Every prefix comparison here is between equal slopes.
        return add([times(step(f,g,w),M(g,e[:-1],w)) for g in gs
                    if dominates(g,e[:-1])])

    L = {}
    for e in states:
        terms = [M(states[0],e,False)]
        for f,A in L.items():
            if dominates(f,e):
                p,D = times(A,M(f,e,True))
                terms.append((-p,D))
        L[e] = add(terms)

    p,D = L[states[-1]]
    w = t**3*u if stable else t**(m-1)
    z = t*w
    F = ((1-w*v)*(1-z*t*v**3)
         +v*(1-z)*((1-z*t*v**3)+(1-z*t**2*v**3))
         +v**2*(1-z*t*v)*(1-z*t**2*v)
         +z*v*(1-t)*(1-t*v))
    den = (1-t**2*v)*(1-z*t*v**3)*(1-t*v)**2
    num = v**2*(1-t)**2*(1+t)*(1+t+t**2)*F
    assert p*den == multiply_factors(num,D)
    print("Cross-multiplied identity:", "all m>=8" if stable else f"m={m}",
          "states",len(states),"residual 0",flush=True)

for m0 in range(2,8):
    verify(m0)
verify(20,True)

def example(m,k):
    x = Poly(X,X)
    def q(n):
        return Poly.from_list([1]*n,gens=X)
    S = (q(m-1+k)*q(m+1+3*k)
         +x**k*q(m)*(q(m+1+3*k)+q(m+2+3*k))
         +x**(2*k)*q(m+1+k)*q(m+2+k)
         +x**(m+k)*q(k+1))
    C = (x**(2*k)*q(2)*q(3)*q(2*k+m+1)
         *prod(q(j) for j in range(1,m+1))*prod(q(k+j) for j in range(3,m+1))*S)
    D = C.degree()
    assert D==(m+6)*k+m*m+2*m+3
    assert C.nth(2*k)==C.nth(D)==1
    assert all(C.nth(i)>0 for i in range(2*k,D+1))
    print("m,k",m,k,"support",(2*k,D),"first three",
          [C.nth(2*k+i) for i in range(3)],"last three",
          [C.nth(D-2+i) for i in range(3)],"C(1)",C.eval(1))

example(2,2)
example(8,5)
```
