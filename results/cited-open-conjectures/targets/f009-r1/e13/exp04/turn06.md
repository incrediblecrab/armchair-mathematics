```python
from itertools import product
from math import gcd, comb
import sympy as sp

# Complete the width-one boundary H=1, including q,j at either end.
# There is no interior lattice point, so after polynomiality only
# degrees 2 and 3 need a multiplicity test (degree 4 is top or zero).
def orb(w):
    a,b=w
    return ((a,b),(-b,a-b),(b-a,-a))
def radius(w):
    a,b=w
    return max(abs(a),abs(b),abs(a-b))
def hull(v):
    v=sorted(set(v))
    def half(v):
        s=[]
        for a,b in v:
            while len(s)>1:
                c,d=s[-2]; e,f=s[-1]
                if (e-c)*(b-d)>(f-d)*(a-c): break
                s.pop()
            s.append((a,b))
        return s
    return half(v)[:-1]+half(v[::-1])[:-1]
def pick(K):
    edges=list(zip(K,K[1:]+K[:1]))
    a=sum(x*v-y*u for (x,y),(u,v) in edges)
    b=sum(gcd(x-u,y-v) for (x,y),(u,v) in edges)
    return lambda m:(a*m*m+b*m)//2+1
def cv(d,f,i):
    return sum((-1)**k*comb(d+1,k)*f(i-k) for k in range(i+1))
def times(f,p,i):
    return sum(a*f(i-k) for k,a in enumerate(p[:i+1]))
def prism(L,p,i):
    return times(lambda k:cv(3,lambda m:(1+m)*L(m),k),p,i)
def pure(n,i):
    def L(m):
        def b4(k): return (k+1)*(k+2)*(k+3)*(k+4)
        num=sum(a*b4(2*n*m-k) for k,a in enumerate((1,2,3,2,1)))
        return (1+m)*(num//24 if isinstance(num,int) else num/24)
    return cv(5,L,i)
def hx(k): return 3*k*(k+1)+1
def coarse(E,s,i):
    X=prism(lambda m:hx(s*m),[1,1,1],i)
    S=prism(lambda m:hx(s*m),[1,2,1],i)
    B,U=(1,2,3,2,1)[i],(1,0,1,0,1)[i]
    return E-2*X-3*S-2*B-6*U

x,c,s=sp.symbols('x c s')
def cert(ps):
    for cut in range(1,101):
        C=[sp.Poly(p.subs(c,cut+x),x) for p in ps]
        if all(min(p.coeffs())>=0 for p in C):
            return cut,[(p.TC(),min(p.coeffs())) for p in C]
    raise ArithmeticError
P=[]; Q=[]
for i in (2,3):
    assert min(sp.Poly(-sp.diff(coarse(0,s,i),s).subs(s,x+1),x).coeffs())>=0
    P.append(coarse(pure(c,i),2*c,i))
    Q.append(coarse(cv(4,lambda m:hx(c*m)**2,i),sp.Rational(5,2)*c+2,i))
N,A=cert(P); C,B=cert(Q)
print("H=1: n>=N,r<=2n:",N,A,"; floor(2r/5)>=C,r>=2n:",C,B)

def gaps(n,w,i):
    T=orb(w); X=pick(hull(orb((2*n,0))+orb((n+1,n))+T))
    S=pick(hull(orb((n,0))+orb(((n+2)//2,(n+1)//2))+T))
    X0=pick(hull(orb((2*n,0))))
    B,U=(1,2,3,2,1)[i],(1,0,1,0,1)[i]
    xx=prism(X,[1,1,1],i); ss=prism(S,[1,2,1],i)
    xx0=prism(X0,[1,1,1],i)
    E=pure(n,i)
    if radius(w):
        L=pick(hull(T))
        E=max(E,cv(4,lambda m:L(m)**2,i))
    return (E-2*xx+B-3*(ss-U),E-2*xx+B-3*U,
            E+4*xx0+4*B-3*ss-6*U,E+xx0-2*B)

R=(5*C-1)//2
rmax=max(R,2*(N-1))
W=sorted({min(orb(w)) for w in product(range(-rmax,rmax+1),repeat=2) if radius(w)<=rmax})
left=[]; mins=[None,None]; cnt=0
for n in range(1,max(N-1,R//2)+1):
    for w in W:
        r=radius(w)
        if (r<=2*n and n>=N) or (r>=2*n and 2*r//5>=C): continue
        cnt+=1
        for i in (2,3):
            g=min(gaps(n,w,i))
            if mins[i-2] is None or g<mins[i-2]: mins[i-2]=g
            if g<0: left.append((n,w,i,g))
print("residual (n,w) count:",cnt,"least degreewise gaps:",mins,
      "remaining inconclusive:",left)
```
