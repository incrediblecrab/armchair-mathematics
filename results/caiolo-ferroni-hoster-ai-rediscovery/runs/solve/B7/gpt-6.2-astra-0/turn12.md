```python
# In a high-q projective geometry supported on chains of a rooted forest,
# the leading descent enumerator comes from linear extensions of the forest.
# Search that limiting polynomial via ordinary Chow polynomials of ideal lattices.
from functools import lru_cache as memo
from collections import Counter
from math import comb,log,exp
import time,random,numpy as np,sympy as sp
C=memo(None)
R=[0];L=[()];I={():0}
def node(c):
    k=tuple(sorted((i,int(n)) for i,n in c.items() if n))
    if k not in I:
        I[k]=len(R);R.append(max(R[i] for i,n in k)+1);L.append(k)
    return I[k]
@C
def mult(a,b):
    if not a:return b
    if not b:return a
    if a>b:return mult(b,a)
    c=Counter()
    for i,n in L[a]+((a,1),):
        for j,m in L[b]+((b,1),):
            if (i,j)!=(a,b):c[mult(i,j)]+=n*m
    return node(c)
@C
def aug(a):
    c=Counter({0:1})
    for i,n in L[a]:c[aug(i)]+=n
    return node(c)
@C
def HG(a):
    if not a:return (1,),(1,)
    # G inverse on intervals is (1+x+...+x^d) for d=0 and
    # -(x+x^2+...+x^{d-1})? Instead use ordinary FY ending formulas:
    # ordinary Chow chains start at bottom optionally, do not have to reach top.
    # G(a)=sum_{w} x^{rk(a)-rk(w)}H_{w,top}, which uses upper intervals;
    # implement via chain expansion grouped by last element, with remaining
    # tail factor (1+...+x^{d-1}); forced selected endpoint: x+...+x^{d-1}.
    r=R[a];f=[0]*(r+1);h=[0]*(r+1)
    for i,n in L[a]:
        d=r-R[i]
        for j,b in enumerate(HG(i)[0]):
            h[j]+=n*b
            for z in range(j+1,j+d):f[z]+=n*b
    # f counts chains of selected flats ending at top; H includes those
    # ending anywhere, including top. For Boolean rank2 expect 1+x.
    return tuple(f),tuple((u+v) for u,v in zip(f,h))[:-1]
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def check(g):
    while g and not g[-1]:g.pop()
    if len(g)<3:return 1e99
    l=[log(c) for c in g];s=(l[0]-l[-1])/(len(g)-1);l=[v+s*i for i,v in enumerate(l)]
    z=sorted(abs(i) for i in np.roots([exp(v-max(l)) for v in reversed(l)]))
    for j,(a,b) in enumerate(zip(z,z[1:]),1):
        p,q=(-exp(s)*(a*b)**.5).as_integer_ratio();y=g[-1];w=q
        for c in g[-2::-1]:y=y*p+c*w;w*=q
        if (-1)**j*y<=0:
            t=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            if any(f.count_roots(-sp.oo,0)<f.degree() for f,e in t.sqf_list()[1]):return -1
            break
    return min(b/a for a,b in zip(z,z[1:]))
print("check chain vs Boolean rank 4:",HG(aug(aug(aug(aug(0)))))[1],HG(mult(mult(aug(0),aug(0)),mult(aug(0),aug(0))))[1],flush=True)
rng=random.Random(709487);start=time.monotonic();best={};seen=set()
for k in range(16000):
    r=rng.randint(6,27)
    par=[-1]+[rng.randint(-1,i-1) for i in range(1,r)]
    a=[0]*(r+1)
    for i in range(r-1,-1,-1):a[par[i]]=mult(a[par[i]],aug(a[i]))
    if a[-1] in seen:continue
    seen.add(a[-1]);h=HG(a[-1])[1];g=gamma(h);v=check(g)
    if v<best.get(r,(1e99,))[0]:best[r]=v,par
    if v<0:
        print("FOUND limiting forest",par,"H",h,"gamma",g,flush=True);break
    if len(R)>125000 or time.monotonic()-start>150:break
print("searched",len(seen),"distinct forest lattices;",len(R),"states")
print(sorted((k,round(v[0],4)) for k,v in best.items()))
```
