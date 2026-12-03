```python
import importlib.util
from functools import cache
from itertools import product
from math import prod

spec = importlib.util.spec_from_file_location("mac_transition", "mac_transition_r3mz6_cx.py")
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
t,u,v = A.t,A.u,A.v

# Certify the chamber used by bottom(20,True). Coordinates 0 and 1
# have slope one in m, and all later coordinates have slope zero.
N, B = 20, 8
def slope(i):
    return int(i < 2)

def strip_bounds(f, g):
    for i in range(len(g)):
        assert f[i] >= g[i] >= f[i+1]
        assert g[i]-f[i+1] >= (N-B)*(slope(i)-slope(i+1))
        for j in range(i,len(g)):
            for l in range(f[i]-g[i]):
                a,b = g[i]-g[j]+l, g[i]-f[j+1]+l
                for n,s in ((a,slope(i)-slope(j)),(a+1,slope(i)-slope(j)),
                            (b,slope(i)-slope(j+1)),(b+1,slope(i)-slope(j+1))):
                    assert s == int(n > N//2)
                    assert n-(N-4)*s >= 0

@cache
def certify(f,e):
    if not A.dom(f,e) or f==e or len(f)==1:
        return
    if len(f)==2:
        strip_bounds(f,(e[0],))
        return
    r=e[-1]-f[-1]
    if r<0:
        return
    for ds in product(range(r+1),repeat=len(f)-1):
        if sum(ds)!=r:
            continue
        valid=True
        for i,d in enumerate(ds):
            gap=f[i]-f[i+1]-d
            s=slope(i)-slope(i+1)
            if s:
                assert gap-(N-B)*s>=0
            elif gap<0:
                valid=False
        if not valid:
            continue
        g=tuple(h-d for h,d in zip(f,ds))
        if A.dom(g,e[:-1]):
            strip_bounds(f,g)
            certify(g,e[:-1])

states=A.interval(N)
assert A.interval(B)==[tuple(x-(N-B)*slope(i) for i,x in enumerate(f)) for f in states]
for f in states:
    for e in states:
        certify(f,e)
print("Branch inequalities and all symbolic exponents certified for m >= 8.")

def verify(m,stable=False):
    states,L=A.bottom(m,stable)
    p,D=L[states[-1]]
    w=t**3*u if stable else t**(m-1)
    z=t*w
    F=((1-w*v)*(1-z*t*v**3)
       +v*(1-z)*((1-z*t*v**3)+(1-z*t**2*v**3))
       +v**2*(1-z*t*v)*(1-z*t**2*v)
       +z*v*(1-t)*(1-t*v))
    den=(1-t**2*v)*(1-z*t*v**3)*(1-t*v)**2
    num=v**2*(1-t)**2*(1+t)*(1+t+t**2)*F
    assert p*den == A.mulfac(num,D)
    print("exact positive decomposition:", "all m >= 8" if stable else f"m={m}",
          "states",len(states))
for m in range(2,B):
    verify(m)
verify(N,True)

def example(m,k):
    from sympy import Poly,Symbol
    x=Symbol("x")
    def q(n): return Poly.from_list([1]*n,gens=x)
    X=Poly(x,x)
    S=(q(m-1+k)*q(m+1+3*k)
       +X**k*q(m)*(q(m+1+3*k)+q(m+2+3*k))
       +X**(2*k)*q(m+1+k)*q(m+2+k)
       +X**(m+k)*q(k+1))
    C=(X**(2*k)*q(2)*q(3)*q(2*k+m+1)
       *prod(q(j) for j in range(1,m+1))*prod(q(k+j) for j in range(3,m+1))*S)
    assert C.degree()==(m+6)*k+m*m+2*m+3
    assert all(C.nth(i)>0 for i in range(2*k,C.degree()+1))
    print("example",m,k,"endpoints",2*k,C.degree(),"first/last three",
          [C.nth(2*k+i) for i in range(3)],list(reversed(C.all_coeffs()[:3])),
          "C(1)",C.eval(1))
example(2,2)
example(8,5)
```
