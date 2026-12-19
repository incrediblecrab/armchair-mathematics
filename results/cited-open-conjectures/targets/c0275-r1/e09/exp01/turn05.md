```python
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np

def mask(a): return sum(1 << i for i in a)
def parity(a): return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])
def val(c,a): return parity(a)*c[tuple(sorted(a))] if len(a)==len(set(a)) else 0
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

class Central:
    def __init__(self,c,n):
        U=(1<<n)-1
        r=len(next(iter(c)))
        bs=[mask(a) for a,v in c.items() if v]
        rank=self.rank=[max((s&b).bit_count() for b in bs) for s in range(U+1)]
        coc=set()
        for a in combinations(range(n),r-1):
            v=[val(c,a+(i,)) for i in range(n)]
            p=mask(i for i,x in enumerate(v) if x>0)
            m=mask(i for i,x in enumerate(v) if x<0)
            if p|m: coc.update(((p,m),(m,p)))
        faces=defaultdict(set)
        for t in range(U+1):
            supports=[p|m for p,m in coc if not(p&~t or m&t)]
            union=0
            for w in supports: union|=w
            if union!=U: continue
            us={0}
            for w in supports: us.update([w|a for a in us])
            for w in us: faces[U^w].add(t&w)
        L=self.L=sorted(faces,key=lambda s:(s.bit_count(),s))
        self.ix={s:i for i,s in enumerate(L)}
        z=np.array([[int(h&~k==0) for k in L] for h in L],dtype=np.int64)
        mu=self.mu=np.eye(len(L),dtype=np.int64)
        for i in reversed(range(len(L))):
            mu[i]-=mu[np.flatnonzero(z[i,i+1:])+i+1].sum(axis=0)
        rk=np.array([rank[k] for k in L])
        sign=1-2*((rk[None,:]-rk[:,None])%2)
        T=abs(mu)@z
        self.Tinv=T*sign
        self.beta=-sign*((mu@z)*rk[None,:]-(mu*rk[None,:])@z)
        stats=Counter()
        self.proj={}
        for k in L:
            below=[h for h in L if not h&~k]
            for h in below:
                self.proj[h,k]={p&k for p in faces[h]}
            for h in below:
                a=np.array(sorted(self.proj[h,k]),dtype=np.int16)
                d=a[:,None]^a[None,:]
                euler=np.zeros_like(d)
                for l in below:
                    if h&~l: continue
                    w=k^l
                    ii=np.flatnonzero([int(p)&w in self.proj[l,k] for p in a])
                    euler[ii]+=(-1)**(rank[l]-rank[h])*((d[ii]&(l^h))==0)
                assert np.array_equal(euler,d==(k^h)),(h,k)
                stats["intervals"]+=1
                stats["ordered local tope pairs"]+=len(a)**2
                if k==h: stats["rank-zero identity cases"]+=1
                else:
                    stats["equal-base zeros"]+=len(a)
                    stats["antipodal ones"]+=len(a)
                    stats["intermediate zeros"]+=len(a)*(len(a)-2)
        print("Central signed new-face sums, rank",r,dict(stats),flush=True)

N,M=Central(nc,11),Central(mc,12)
stats=Counter()
example=None
for j in M.L:
    if j&g: continue
    highs=[k for k in N.L if not j&~k]
    low=highs[0]
    assert all(not low&~k for k in highs)
    # Bucket finite flats by joining with g in M/J. The join can add
    # multiple labels, but always has rank exactly one higher.
    buckets=Counter()
    for l in M.L:
        if l&g or j&~l: continue
        h=next(k for k in highs if not l&~k)
        assert M.rank[h|g]==M.rank[l]+1
        buckets[h]+=int(M.mu[M.ix[j],M.ix[l]])
    mass={}
    for h in highs:
        m=int(M.mu[M.ix[j],M.ix[h|g]])
        assert buckets[h]==-m
        mass[h]=abs(m)
    for k in highs:
        below=[h for h in highs if not h&~k]
        count=sum(bool(p&g) for p in M.proj[j,k|g])
        beta=int(M.beta[M.ix[j],M.ix[k|g]])
        assert count==sum(mass[h] for h in below)
        assert beta==sum((-1)**(N.rank[k]-N.rank[h])*mass[h] for h in below)
        conv=sum(int(N.Tinv[N.ix[h],N.ix[k]])*
                 sum(bool(p&g) for p in M.proj[j,h|g]) for h in below)
        assert conv==beta
        stats["pointed transforms"]+=1
        if low!=j: stats["with parallels to g"]+=1
        if j==768 and k==I:
            example=(j,low^j,[(h,mass[h],int(N.Tinv[N.ix[h],N.ix[k]]),
                                sum(bool(p&g) for p in M.proj[j,h|g]))
                               for h in below],count,beta)
print("Finite denominator transform from signed join buckets:",dict(stats))
print("Explicit parallel contraction: J, parallel mask, "
      "(H,mass,Tinv(H,I),positive topes at H),positive topes,beta =",example)
```
