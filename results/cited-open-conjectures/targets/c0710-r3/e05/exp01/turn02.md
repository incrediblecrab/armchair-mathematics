```python
from pathlib import Path
import sys

work = Path("/tmp/rudin_g2_s1xbdeq8")
sys.path.insert(0, str(work))
src = r'''
from sympy import Poly, Symbol, Rational, prod
from descent import model
X = Symbol("X")

def multiples(T, p=None):
    E, y = model(T)
    if p:
        assert len({e % p for e in E}) == 5 and y % p
    def poly(a):
        return Poly(a, X, modulus=p) if p else Poly(a, X, domain="QQ")
    def div(a,b):
        return int(a)*pow(int(b),-1,p) % p if p else Rational(a,b)
    x = poly(X)
    f = prod(x-e for e in E)
    u,v = poly(1),poly(0)
    while True:
        yield u,v
        u0,v0 = u.eval(0),v.eval(0)
        if not u0 and (not (v0+y)%p if p else v0 == -y):
            u = u.exquo(x)
            v = v.rem(u)
        else:
            c = div(y-v0,u0) if u0 else div((f-v*v).exquo(u).eval(0),2*y)
            ell = v+u*c
            u = u*x
            if u.degree() > 2:
                u = (f-ell*ell).exquo(u).monic()
                v = (-ell).rem(u)
            else:
                v = ell.rem(u)
        assert (f-v*v).rem(u).is_zero

def red(z,mod):
    a,b = z.as_numer_denom()
    return int(a)*pow(int(b),-1,mod) % mod

def disk_certificate(T,p):
    E,y = model(T)
    for n,(u,v) in enumerate(multiples(T,p)):
        if n and u.degree() == 0:
            break
        assert n <= (1+p**0.5)**4
    for j,(u,v) in enumerate(multiples(T)):
        if j == 2:
            assert u == Poly(X**2,X,domain="QQ") and v.eval(0)==y
        if j == n+2:
            break
    assert u.degree()==2 and red(u.nth(1),p)==red(u.nth(0),p)==0
    assert red(v.nth(0),p)==y%p
    s,h = u.nth(1),u.nth(0)
    assert s or h
    k = 1
    while red(s,p**(k+1))==red(h,p**(k+1))==0:
        k+=1
    mod=p**(k+1)
    ds,dh=red(s,mod)//(p**k),red(h,mod)//(p**k)
    f=Poly(prod(X-e for e in E),X)
    c0=pow(2*y,-1,p)
    c1=-int(f.diff().eval(0))*pow(4*y**3,-1,p)%p
    # At A=2P, u=x^2+s*x+h. The differential for g(x)dx/(2Y)
    # is minus the x coefficient of g(x)(x ds+dh)/(2v) modulo x^2.
    # B=(n+2)P has the same reduction as A. The formal logarithm on
    # p^k times the disk parameters agrees with its linear term mod p^(k+1).
    l0,l1=-(c0*ds+c1*dh)%p,-c0*dh%p
    assert l0 or l1
    return dict(p=p, order_P_mod_p=n, k=k, modulus=mod,
                B_u=(1,red(s,mod),red(h,mod)),
                B_v=(red(v.nth(1),mod),red(v.nth(0),mod)),
                A_v=(red(Rational(f.diff().eval(0),2*y),mod),y%mod),
                scaled_log=(l0,l1),annihilator_mod_p=(l1,(-l0)%p),
                nonzero_at_both_infinities=bool(l1))
'''
(work/"disk.py").write_text(src)
from descent import T0, S
from disk import disk_certificate
for p in (7,11,13):
    if len({i%p for i in T0})==6:
        print(T0, disk_certificate(T0,p),flush=True)
```
