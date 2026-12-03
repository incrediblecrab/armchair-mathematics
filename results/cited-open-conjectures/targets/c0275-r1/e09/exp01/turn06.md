```python
from itertools import combinations
from collections import defaultdict, Counter
from math import comb, isqrt, prod
from sympy import prevprime
import numpy as np

def mask(a):
    return sum(1 << i for i in a)

def parity(a):
    return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])

def val(c,a):
    return parity(a)*c[tuple(sorted(a))] if len(a)==len(set(a)) else 0

def dual(c,n):
    r=len(next(iter(c)))
    def d(a):
        b=tuple(i for i in range(n) if i not in a)
        return parity(a+b)*c[b]
    return {a:d(a) for a in combinations(range(n),n-r)}

def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def meet(a,b,c,d):
    v=cross(cross(a,b),cross(c,d))
    return tuple(x*(1 if v[2]>0 else -1) for x in v)

A,B,C,D,E,F=[(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
pts=(A,B,C,D,E,F,meet(A,E,B,D),meet(A,F,C,D),meet(B,F,C,E))
c={}
for i,j,k in combinations(range(9),3):
    v=sum(x*y for x,y in zip(cross(pts[i],pts[j]),pts[k]))
    c[i,j,k]=(v>0)-(v<0)
assert c[6,7,8]==0
c[6,7,8]=1
labels=(0,1,2,3,4,5,7,8)
nc={}
for a in combinations(range(11),4):
    u=tuple(labels[i] for i in a if i<8)
    nc[a]=val(c,u) if len(u)==3 else val(c,u+(6,)) if len(u)==2 else 0
dc=dual(nc,11)
ext=dict(dc)
for a in combinations(range(11),6):
    ext[a+(11,)]=next((v for i in range(11) if (v:=val(dc,a+(i,)))),0)
mc=dual(ext,12)
I,g=2047,2048

coc=set()
for a in combinations(range(12),4):
    v=[val(mc,a+(i,)) for i in range(12)]
    p=mask(i for i,x in enumerate(v) if x>0)
    m=mask(i for i,x in enumerate(v) if x<0)
    if p|m: coc.update(((p,m),(m,p)))
assert all((4095^(p|m)).bit_count()==4 for p,m in coc if p&g)
B=[]
inc=defaultdict(list)
for t in range(g,2*g):
    cc=[(p,m) for p,m in coc if not (p&~t or m&t)]
    if not cc or any(not p&g for p,m in cc): continue
    us={0}
    for p,m in cc:
        us.update([w|p|m for w in us])
    if 4095 not in us: continue
    i=len(B)
    B.append(t&I)
    for w in us:
        if w&g: inc[4095^w,t&w].append(i)
n=len(B)
assert n==115
print("Direct bounded-face counts:",sorted(Counter(4-j.bit_count() for j,v in inc).items()))

# Conjugate S_q by diag((-q)^|P|), obtaining entries
# t^|Q\P| sum_G (t-1)^dim(G). Each entry has degree <= 4.
h=np.zeros((5,n,n),dtype=np.int64)
for (j,v),ii in inc.items():
    d=4-j.bit_count()
    for a in range(d+1):
        h[a][np.ix_(ii,ii)]+=comb(d,a)*(-1)**(d-a)
coef=np.zeros_like(h)
for i,p in enumerate(B):
    for j,u in enumerate(B):
        a=(u&~p).bit_count()
        for d in np.flatnonzero(h[:,i,j]):
            assert a+d<=4
            coef[a+d,i,j]=h[d,i,j]
deg=4*n
target=((11,26),(8,16),(6,6),(3,29))
assert deg==sum((s-1)*e for s,e in target)
norm=np.abs(coef).sum(axis=0)
# Hadamard on |t|=1 followed by Cauchy's coefficient bound.
bound=isqrt(prod(int(x) for x in (norm*norm).sum(axis=1)))+prod(s**e for s,e in target)
print("Degree bound, bit length of absolute coefficient difference bound:",deg,bound.bit_length(),flush=True)

def mod_dets(ts,p):
    b=len(ts)
    x=ts[:,None,None]
    v=np.broadcast_to(coef[4],(b,n,n)).copy()
    for d in range(3,-1,-1): v=(v*x+coef[d])%p
    det=np.ones(b,dtype=np.int64)
    for i in range(n):
        diag=v[:,i,i].copy()
        for z in np.flatnonzero(diag==0):
            k=np.flatnonzero(v[z,i+1:,i])
            if not k.size:
                det[z]=0
                diag[z]=1
            else:
                j=i+1+int(k[0])
                v[z,[i,j]]=v[z,[j,i]]
                det[z]=-det[z]
                diag[z]=v[z,i,i]
        det=det*diag%p
        if i+1==n: break
        inv=np.array([pow(int(a),-1,p) for a in diag],dtype=np.int64)
        f=v[:,i+1:,i]*inv[:,None]%p
        v[:,i+1:,i+1:]=(v[:,i+1:,i+1:]-f[:,:,None]*v[:,None,i,i+1:])%p
    return det

def rhs(t,p):
    return prod(pow(sum(pow(t,j,p) for j in range(s))%p,e,p) for s,e in target)%p

P=1
ps=[]
p=2**30
while P<=bound:
    p=int(prevprime(p))
    for lo in range(0,deg+1,12):
        ts=np.arange(lo,min(lo+12,deg+1),dtype=np.int64)
        got=mod_dets(ts,p)
        want=[rhs(int(t),p) for t in ts]
        assert np.array_equal(got,want),(p,ts,got,want)
    ps.append(p)
    P*=p
    if len(ps)%5==0: print("Certified prime components:",len(ps),flush=True)
print("Exact face polynomial certificate: primes",len(ps),"from",ps[0],"down to",ps[-1],
      "; evaluation points per prime",deg+1,"; modulus bits",P.bit_length(),
      "; modulus exceeds coefficient bound:",P>bound)
print("det S_q = [11]_t^26 [8]_t^16 [6]_t^6 [3]_t^29, t=q^2")
```
