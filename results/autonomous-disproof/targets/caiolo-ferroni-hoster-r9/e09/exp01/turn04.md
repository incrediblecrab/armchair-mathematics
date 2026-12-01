```python
from math import comb
from functools import lru_cache
from fractions import Fraction as F
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def lin(terms,d):
    z = [0]*(d+1)
    for a,p in terms:
        for i,v in enumerate(p):
            z[i] += a*v
    return tuple(z)

@lru_cache(None)
def tq(p,s):
    return lin((((-1)**(s+i)*C(s-i,i),(0,)*i+p)
                for i in range(s//2+1)),len(p)-1+s//2)

@lru_cache(None)
def boo(s):
    if not s:
        return (1,)
    return lin(((-C(s,i),tq(boo(i),s-i)) for i in range(s)),s//2)

@lru_cache(None)
def circ(b,k):
    s = b-1+k
    return lin([(-(C(b+k,h)-b*C(k,h-b+1)-C(k,h-b)),tq(boo(h),s-h))
                for h in range(s)]
               +[(-C(k,j),tq(circ(b,j),k-j)) for j in range(k)],s//2)

@lru_cache(None)
def basis(r):
    d = (r-1)//2
    D = {}
    for b in range(3,r+1):
        p = []
        for k in range(r-b+1):
            s = r-b-k
            terms = [(1,tq(circ(b,k),s)),(-b,tq(boo(b-1+k),s))]
            if s:
                terms.append((-1,tq(boo(b+k),s-1)))
            p.append(lin(terms,d))
        D[b] = p
    return [tq(boo(i),r-1-i) for i in range(r)],D

def profile(r,n):
    d=(r-1)//2
    us,ds=basis(r)
    return (lin(((C(n,i),p) for i,p in enumerate(us)),d),
            {b:lin(((C(n-b,k),p) for k,p in enumerate(ps)),d) for b,ps in ds.items()})

def upper(r,n,b):
    return F(C(r+1,b),C(n,b))

def near(r,n,b):
    w = F(b*C(n-b,r-b)+C(n-b,r-b-1),C(n,r-1))
    assert w == F(C(r-1,b)+(n-r+1)*C(r-1,b-1),C(n,b))
    return w

def disc(v):
    a,b,c,d=v[::-1]
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def sturm(v):
    t = sp.symbols("t")
    p = sp.Poly.from_list(v[::-1],t)
    s = p.sturm()
    def variations(sg):
        sg=[sp.sign(a) for a in sg if a]
        return sum(a!=b for a,b in zip(sg,sg[1:]))
    return (p.sqf_list()[0],[(q.degree(),m) for q,m in p.sqf_list()[1]],
            tuple(variations(sg) for sg in
                  ([(-1)**q.degree()*q.LC() for q in s],[q.eval(0) for q in s],
                   [q.LC() for q in s])))

for r in range(7,11):
    first=None
    for n in range(r+1,4*r+1):
        U,D=profile(r,n)
        for b,p in D.items():
            w=upper(r,n,b)
            g=lin([(w.numerator,U),(w.denominator,p)],len(U)-1)
            if min(g[0],g[-1])<=0:
                first=(n,b,g[0],g[-1],str(w),str(near(r,n,b)))
                break
        if first:
            break
    print("first endpoint obstruction of original simplex: r;(n,b,scaled const,scaled lead,upper cost,near cost)",
          r,first,flush=True)

# Look specifically for *positive-gamma* integer mixed formal profiles where the
# original (r+1)-packing constraint permits a genuine complex pair. Near packing
# is tested separately; such a formal object is never counted as a matroid.
for r in (7,8):
    found=None
    lines=0
    for n in range(r+1,81):
        U,D=profile(r,n)
        for b in range(3,r):
            for c in range(b+1,r+1):
                w,z=upper(r,n,b),upper(r,n,c)
                for i in range(1,min(250,int((1-z)/w))+1):
                    A=tuple(u+i*v for u,v in zip(U,D[b]))
                    limit=min([int((1-i*w)/z)]+[(a-1)//-v for a,v in zip(A,D[c]) if v<0])
                    if limit<1 or any(a<=0 for a in A):
                        continue
                    lines+=1
                    # Exact integer probes at both ends and interior dyadic quantiles.
                    js=set(range(1,min(limit,6)+1))|set(range(max(1,limit-8),limit+1))
                    js.update(max(1,limit*k//16) for k in range(1,16))
                    for j in sorted(js):
                        g=tuple(a+j*v for a,v in zip(A,D[c]))
                        if min(g)>0 and disc(g)<0:
                            w1=i*w+j*z
                            w2=i*near(r,n,b)+j*near(r,n,c)
                            assert w1<=1<w2
                            found=(n,b,i,c,j,str(w1),str(w2),g,disc(g),sturm(g))
                            break
                    if found: break
                if found: break
            if found: break
        if found: break
    print("r",r,"positive-gamma pencil lines",lines,
          "first formal nonreal: (n,b,m_b,c,m_c,upper,near,G,disc,sqf/Sturm)",found,flush=True)
```
