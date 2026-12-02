```python
from functools import cache
from itertools import product
from math import comb, prod
from collections import Counter
import numpy as np
import importlib.util
print("flint available:",importlib.util.find_spec("flint") is not None,flush=True)

@cache
def gb(p,n,k):
    if not 0 <= k <= n: return 0
    if not k: return 1
    return gb(p,n-1,k-1)+p**k*gb(p,n-1,k)

@cache
def fac(p,k):
    return prod(p**i-1 for i in range(1,k+1))

@cache
def nw(p,q,s,h,j,b):
    return gb(p,h,b)*sum((-1)**i*p**comb(i,2)*gb(p,h-b,i)*gb(q,s-b-i,j-b-i)
                         for i in range(min(h-b,j-b)+1))

xs=(0,1,-1)
def D(g,x): return (-1)**g*sum(x**i for i in range(g+1))

@cache
def F(p,q,s,h,l):
    if not s+l: return (1,1,1)
    out=[0,0,0]
    for j in range(s+1):
        for k in range(l+1):
            g=s+l-j-k
            if not g: continue
            for b in range(min(h,j)+1):
                n=nw(p,q,s,h,j,b)*gb(p,l,k)*p**((h-b)*k)
                for i,z in enumerate(F(p,q,j,b,k)):
                    out[i]-=n*D(g,xs[i])*z
    return tuple(out)

@cache
def local(p,q,j,b,k):
    g=5-j-k
    h0,h1,hm=(z*((-x)**g-D(g,x)) for x,z in zip(xs,F(p,q,j,b,k)))
    assert not (h1-16*h0-hm)%4
    return h0,(h1-16*h0-hm)//4,hm

def factors(vals):
    # Coefficients of product (v*T-1) in T.
    c=[1]
    for v in vals:
        c=[b*v-a for a,b in zip(c+[0],[0]+c)]
    return c

def raw(p,q,d0,n0,df,nf,L):
    # U=p^(d-d0), V=(q/p^L)^(d-d0), W=p^(n-n0), with n=m-d.
    # Return coefficients in U,V,W of fac(p,4)*fac(q,4) times gamma.
    coeff={}
    scale=fac(p,4)*fac(q,4)
    for k in range(min(n0,4)+1):
        gz=factors(p**(n0-i) for i in range(k))
        for j in range(min(d0,4-k)+1):
            for a in range(j+1):
                gx=factors(p**(d0-i) for i in range(a))
                gy=factors(q**(d0-i) for i in range(a,j))
                den=fac(p,a)*fac(p,k)*fac(q,j-a)
                assert scale%den==0
                T=[0,0,0]
                for b in range(a+1):
                    # [d:b]_p [d-b:a-b]_p = [d:a]_p [a:b]_p
                    v=(-1)**(a-b)*p**(comb(a-b,2)+(d0-b)*k)*gb(p,a,b)
                    for i,c in enumerate(local(p,q,j,b,k)):
                        T[i]+=c*v
                for u,v,w in product(range(len(gx)),range(len(gy)),range(len(gz))):
                    idx=((u+k+L*v)*df,v*df,w*nf)
                    z=gx[u]*gy[v]*gz[w]*(scale//den)
                    h=coeff.setdefault(idx,[0,0,0])
                    for i in range(3): h[i]+=T[i]*z
    shape=tuple(max(a[i] for a in coeff)+1 for i in range(3))
    G=[np.zeros(shape,dtype=object) for _ in range(3)]
    for idx,vals in coeff.items():
        for g,v in zip(G,vals): g[idx]=v
    return G

def shift(a):
    # Substitute U=1+u, V=1+v, W=1+w.
    for i in range(3):
        b=a.swapaxes(0,i)
        c=b.copy()
        for h in range(len(b)):
            for j in range(h): c[j]+=comb(h,j)*b[h]
        a=c.swapaxes(0,i)
    return a

def convolve(a,b):
    out=np.zeros(tuple(m+n-1 for m,n in zip(a.shape,b.shape)),dtype=object)
    for idx in np.ndindex(a.shape):
        if a[idx]:
            sl=tuple(slice(k,k+s) for k,s in zip(idx,b.shape))
            out[sl]+=a[idx]*b
    return out

def checked(p,q,d,n,df,nf,L):
    a,b,c=map(shift,raw(p,q,d,n,df,nf,L))
    ac=4*convolve(a,c)
    b2=convolve(b,b)
    delta=b2-ac
    return (min(delta.flat)>=0,delta[0,0,0]>0,min((delta-ac).flat)>=0,
            min(a.flat)>=0 and min(b.flat)>=0 and min(c.flat)>=0)

print("Unbounded dimension test for p,q fixed: df means all d>=d0, nf all n>=n0.",flush=True)
for L,exps in [(1,(1,2,3,5)),(2,(2,3,5))]:
    for e in exps:
        cnt=Counter()
        bad=[]
        for p in (2,3,5,11):
            q=p**e
            for d,n in product(range(2,6),range(5)):
                if d+n<5: continue
                df,nf=int(d==5),int(n==4)
                good,strict,strong,pos=checked(p,q,d,n,df,nf,L)
                cnt[good,strict,strong,pos]+=1
                if not good: bad.append((p,d,n))
        print("L,e",L,e,"sign profiles (Delta coeffs>=0, const>0, B^2>=8AC coeffs, gamma coeffs>=0):",
              dict(cnt),"first failures",bad[:10],flush=True)

# Cross-check the symbolic dimension formula at non-base dimensions
# against direct top-type counting, without any polynomial extension.
p,q,d,n=2,8,7,6
g=raw(p,q,5,4,1,1,2)
u,v,w=p**(d-5),(q//p**2)**(d-5),p**(n-4)
z=fac(p,4)*fac(q,4)
sym=tuple(sum(h[i,j,k]*u**i*v**j*w**k for i,j,k in np.ndindex(h.shape))//z for h in g)
direct=[0,0,0]
for k in range(5):
    for j in range(5-k):
        for b in range(j+1):
            cnt=nw(p,q,d,d,j,b)*gb(p,n,k)*p**((d-b)*k)
            for i,c in enumerate(local(p,q,j,b,k)): direct[i]+=c*cnt
assert sym==tuple(direct)
print("cross-check (p,q,m,d)=(2,8,13,7): gamma",sym)
```
