```python
from math import comb, gcd, lcm
from fractions import Fraction as F
import numpy as np
from scipy.spatial import ConvexHull

J=(1,3,5,7)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,s,j):return sum((-1)**i*C(j,i)*C(n-j,s-i) for i in range(j+1))
def profiles(n):
    Q=C(n,2)
    top=min(84+84//(n-1),sum(C(n,s)*abs(n-2*s)*32 for s in range(n+1))//2**n)
    k,t=np.meshgrid(np.arange(-top,top+1,dtype=np.int64),np.arange(Q+1,dtype=np.int64))
    k,t=k.ravel(),t.ravel()
    layers=[(32*C(n,s),[K(n,s,j) for j in J]) for s in range(3,n//2+1)]
    blocks=[]
    for s in range(n+1):
        v=(n-1)*s-t
        p=4*(v-11*s+35)-3*k
        q=-8*(v-9*s+21)+3*k
        a=np.column_stack((k,p,q,32-k-p-q))
        for b,w in layers:
            h=b-a@w
            a=a[(h>=0)&(h<=2*b)&(h%64==0)]
        blocks.append(a)
    return np.concatenate(blocks)
def facets(points):
    pts=points[:,:3]
    H=ConvexHull(pts)
    out=set()
    for i,j,k in H.simplices:
        w=np.cross(pts[j]-pts[i],pts[k]-pts[i])
        g=gcd(*map(int,w))
        if not g:continue
        w=w//g
        b=int(w@pts[i])
        if max(pts@w)>b:w=-w;b=-b
        assert max(pts@w)==b
        out.add((*map(int,w),b))
    return sorted(out)
def dist(n,r,j,h):
    return F(C(r,h)*sum(C(r-h,i)*2**i*C(n-2*r,j-2*h-i)
                        for i in range(j-2*h+1)),C(n,j))
def transfer(n,r):
    return [[dist(n,r,j,(j-i)//2) if i<=j else F(0) for j in J] for i in J[:3]]
def screen(a,T,rows):
    for *w,b in rows:
        c=[sum(x*y for x,y in zip(w,col)) for col in zip(*T)]
        D=lcm(*(x.denominator for x in c))
        c=[int(x*D) for x in c];bd=b*D
        g=gcd(*c,bd)
        if g:c=[x//g for x in c];bd//=g
        if not len(a):break
        assert 4*max(map(abs,c))*int(np.max(np.abs(a)))<2**62 and abs(bd)<2**62
        a=a[a@c<=bd]
    return a
Hs={}
for n in range(7,27):
    a=profiles(n)
    initial=len(a)
    for r in range(1,min(n//2,n-7)+1):
        a=screen(a,transfer(n,r),Hs[n-r])
    wins=a[abs(a[:,0])>=85]
    print(n,initial,len(a),'max',int(max(abs(a[:,0]))),'wins',len(wins),
          'sample',wins[:2].tolist(),flush=True)
    Hs[n]=facets(a[abs(a[:,0])<=84])
```
