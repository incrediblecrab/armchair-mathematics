```python
from functools import cache
from sympy.polys.rings import ring
from sympy import ZZ

R, q = ring("q", ZZ)
one, zero = R.one, R.zero

@cache
def G(n, d):
    if d < 0 or d > n:
        return zero
    if d == 0 or d == n:
        return one
    return G(n-1, d-1) + q**d * G(n-1, d)

def rk(T):
    i,j,h = T
    return min(6, min(i,2)+min(j,4)+h)

def flats(k,l):
    ts = [(i,j,h) for i in (0,1,k) for j in (0,1,2,3,l)
          for h in range(min(k-i,l-j,5)+1) if rk((i,j,h)) < 6]
    return sorted(ts, key=lambda t:(rk(t),t)) + [(k,l,0)]

@cache
def down(U,T):
    I,J,H = U
    i,j,h = T
    if i>I or j>J or i+j+h>I+J+H:
        return zero
    # In the quotient by the selected pure parts, exclude extra pure intersections.
    n = I+J+H-i-j
    s = zero
    for e in range(min(I-i,h)+1):
        for f in range(min(J-j,h-e)+1):
            s += ((-1)**(e+f) * q**(e*(e-1)//2+f*(f-1)//2)
                  * G(I-i,e)*G(J-j,f)*G(n-e-f,h-e-f))
    return G(I,i)*G(J,j)*s

def chow(k,l):
    ts = flats(k,l)
    mi, hp = [], []
    for u,U in enumerate(ts):
        r = rk(U)
        m = [zero]*u+[one]
        for v,V in enumerate(ts[:u]):
            if rk(V)>=r:
                continue
            n = down(U,V)
            if n:
                for t,c in enumerate(mi[v]):
                    if c:
                        m[t] -= n*c
        mi.append(m)
        p = [(-1)**r*m[0]] + [zero]*max(0,r-1)
        for t,T in enumerate(ts[:u]):
            d = r-rk(T)
            if d>=2 and m[t]:
                for a,c in enumerate(hp[t]):
                    w = (-1)**d * m[t]*c
                    for b in range(1,d):
                        p[a+b] += w
        assert p==p[::-1]
        hp.append(p)
    p = hp[-1]
    a = p[0]
    b = p[1]-5*a
    c = p[2]-10*a-3*b
    return a,b,c

a,b,c = chow(3,5)
D = b*b-4*a*c
def asc(p):
    return [int(p.get((i,),0)) for i in range(p.degree()+1)]
def ev(p,n):
    return sum(v*n**i for i,v in enumerate(asc(p)))
print("gamma factors at (3,5):")
for p in (a,b,c):
    print(p.factor_list())
print("D factorization:",D.factor_list())
print("D in ascending powers:",asc(D))
print("gamma(2), D(2):", [ev(p,2) for p in (a,b,c,D)])
print("D(q+2) minimum coefficient:",min(asc(D.compose(q,q+2))))
```
