```python
from math import comb
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Perfect designs: for each old flat rank j, size N[j], number of i-flats L[j][i].
def design(r,q,aff=False,cut=None):
    R=r if cut is None else cut
    ns=[0]+[(q**(j-1) if aff else (q**j-1)//(q-1)) for j in range(1,r+1)]
    L=[[1]+[(q**(j-i)*ga(j-1,i-1,q) if aff else ga(j,i,q)) for i in range(1,j+1)] for j in range(r+1)]
    return ns[:R]+ns[-1:], [row[:j+1] if j<R else L[-1][:R]+[1] for j,row in enumerate(L[:R+1])]
def elcalc(D,d,cap):
    ns,L=D;r=len(ns)-1
    # Number spanning k-subsets of a given old j-flat.
    sp=[[0]*(cap+1) for _ in ns]
    for j in range(r+1):
        for k in range(min(ns[j],cap)+1):
            sp[j][k]=comb(ns[j],k)-sum(L[j][i]*sp[i][k] for i in range(j))
    # types are tagged B or O. Each stores the augmented dual polynomial.
    Fs={}
    def add(tag,R,items):
        f=[0]*(R+2)
        for t,c in items:
            g=Fs[t];gap=R-len(g)+1;w=c*(-1)**(gap+1)
            for k,v in enumerate(g): f[k]+=w*v;f[k+gap+1]-=w*v
        s=0
        for k in range(R+1):s+=f[k];f[k]=s
        Fs[tag]=f[:-1] if R else [1]
    for k in range(cap):
        add(('B',k),k,[(('B',i),comb(k,i)) for i in range(k)])
    for j in range(r+1):
        if ns[j]-j<d or (j!=r and j+d>=cap):continue
        R=j+d if j!=r else cap;row=[]
        for k in range(R):
            c=sum(L[j][i]*sp[i][k] for i in range(max(0,k-d+1),min(k,j)+1))
            if c:row.append((('B',k),c))
        for i in range(j):
            if ns[i]-i>=d and i+d<R: row.append((('O',i),L[j][i]))
        add(('O',j),R,row)
    h=Fs['O',r].copy()
    for t,c in row:
        g=Fs[t];gap=cap-len(g)+1
        for k,v in enumerate(g): h[k+gap]+=(-1)**gap*c*v
    assert h.pop()==0 and h==h[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(h[k])
        for a in range(cap-2*k):h[k+a]-=g[-1]*comb(cap-1-2*k,a)
    return g
def score(g):
    if len(g)<3:return 1
    from math import log,exp
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
best=(1,None);rng=random.Random(632);ct=0
for it in range(3500):
    r=rng.randint(3,14);q=rng.choice([2,3,7,31,257,65537]);a=rng.randrange(2);R=rng.randint(3,r)
    D=design(r,q,a,R);d=rng.randint(1,min(9,D[0][-1]-R)) if D[0][-1]>R else 0
    cap=rng.randint(min(5,R+d),R+d)
    g=elcalc(D,d,cap);s=score(g);ct+=1
    if s<best[0]:best=s,(r,q,a,R,d,cap)
    if s<0:print("suspect",best,g);break
print("searched",ct,"closest",best)
```
