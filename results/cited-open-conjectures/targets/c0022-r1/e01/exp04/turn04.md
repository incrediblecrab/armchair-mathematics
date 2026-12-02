```python
from math import prod
from collections import Counter
import sympy as S

def gaussian(n, j, q):
    if not 0 <= j <= n:
        return 0
    return prod(q**(n-h)-1 for h in range(j)) // prod(q**(h+1)-1 for h in range(j))

def test(q, r):
    d = 2*r+1
    br = lambda j: (q**j-1)//(q-1)
    k = br(r+1)
    c = [br((h+1)//2) for h in range(d+1)]
    b = [k-x for x in c]
    kh = [1]
    for h in range(1,d+1):
        m, rem = divmod(kh[-1]*b[h-1], c[h])
        assert rem == 0
        kh.append(m)
    def T(v):
        return [(c[h]*v[h-1] if h else 0) +
                (b[h]*v[h+1] if h<d else 0) for h in range(d+1)]

    for t in range(1,r+1):
        s = 2*t+1
        e = [int(h==s) for h in range(d+1)]
        prev, cur = e, T(e)
        diag = {}
        for h in range(1,max(4,s)):
            numer = [x-b[h-1]*y for x,y in zip(T(cur), prev)]
            assert all(x%c[h+1]==0 for x in numer)
            prev,cur = cur,[x//c[h+1] for x in numer]
            if h+1 in (2,4):
                diag[h+1] = cur[s]
            if h+1==s:
                near,other = cur[2],cur[4]
        assert kh[2]*near == kh[s]*diag[2] and kh[4]*other == kh[s]*diag[4]
        assert kh[s] == q**(t*(t+1))*gaussian(r,t,q)*gaussian(r+1,t+1,q)
        for a in (1,2):
            assert kh[2*a] == q**(a*a)*gaussian(r,a,q)*gaussian(r+1,a,q)
        def unit(n, exponent):
            x,rem=divmod(n,q**exponent)
            assert rem==0 and n>0
            return x%q
        assert diag[2]%q == (-1)%q
        assert unit(near,t*(t+1)-1) == (-1)%q
        if t==1:
            assert unit(other,0) == (-1)%q
        else:
            assert diag[4]%(q*q)==q
            assert unit(other,t*(t+1)-3) == 1
        assert near != other
        yield t,near,other

qs=(2,3,4,5,7,8,9,11,16,25,27,32,49,64,81)
stats=Counter()
for q in qs:
    for r in range(2,26):
        for t,near,other in test(q,r):
            stats["t=1" if t==1 else "t>=2"]+=1
            if (q,r) in ((3,2),(4,3)):
                print("(q,r,t), common neighbors at parent h=2,4:",(q,r,t),near,other)
print("uniform modular obstruction verified:",dict(stats))

# Check the distance-polynomial identity needed for the general mod-q^2 proof.
x,k,q=S.symbols("x k q")
v2=x*x-k
v3=(x*v2-(k-1)*x)/(q+1)
v4=(x*v3-(k-1)*v2)/(q+1)
coeffs=S.Poly(S.cancel((q+1)**2*v4),x)
print("(q+1)^2 v4, coefficients of x^4,x^2,1:",
      [S.factor(coeffs.nth(i)) for i in (4,2,0)])
assert S.factor(coeffs.nth(0)-(q+1)*k*(k-1))==0

# Check explicit incidence endpoint margin and the nonincidence-plane quotient.
p,R,r=S.symbols("p R r",positive=True)
ue=-(R-1)/(R*(p*p*R-1))
uo=-1/(p*R)
margin=(2*r+1)**2*(1-ue)-(2*r)**2*(1-uo)
assert S.factor(margin-(4*r+1-4*r*r/(p*R)+(2*r+1)**2*(R-1)/(R*(p*p*R-1))))==0
q=p*p
T=S.Matrix([[0,q**2,0,0],[1,0,q**2-1,0],
            [0,q*(q-1),0,q],[0,0,q**2,0]])
u=S.Matrix([1,1/p**3,-1/(q*(q+1)),-p/(q+1)])
assert (T*u-p*u).applyfunc(S.factor)==S.zeros(4,1)
print("r=1,t=1 quotient eigenvalues from determinant:",S.factor(T.charpoly(x).as_expr()))
print("r=1,t=1: 9*(1-u2)-4*(1-u3) =",S.factor(9*(1-u[2])-4*(1-u[3])))
```
