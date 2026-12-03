```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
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
    u=sum(x*y for x,y in zip(cross(pts[i],pts[j]),pts[k]))
    c[i,j,k]=(u>0)-(u<0)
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

class Data:
    def __init__(self,c,n):
        U=(1<<n)-1
        r=len(next(iter(c)))
        bs=[mask(a) for a,v in c.items() if v]
        rank=self.rank=[max((s&b).bit_count() for b in bs) for s in range(U+1)]
        L=self.L=sorted((s for s in range(U+1)
                         if all(rank[s|1<<i]>rank[s] for i in range(n) if not s>>i&1)),
                        key=lambda x:(x.bit_count(),x))
        self.ix={s:i for i,s in enumerate(L)}
        z=np.array([[int(h&~k==0) for k in L] for h in L],dtype=np.int64)
        mu=np.eye(len(L),dtype=np.int64)
        for i in reversed(range(len(L))):
            mu[i]-=mu[np.flatnonzero(z[i,i+1:])+i+1].sum(axis=0)
        rk=np.array([rank[k] for k in L])
        sign=1-2*((rk[None,:]-rk[:,None])%2)
        T=self.T=abs(mu)@z
        self.inv=T*sign
        self.beta=-sign*((mu@z)*rk[None,:]-(mu*rk[None,:])@z)
        assert np.array_equal(T@self.inv,np.eye(len(L),dtype=np.int64))
        coc=set()
        for a in combinations(range(n),r-1):
            v=[val(c,a+(i,)) for i in range(n)]
            p=mask(i for i,x in enumerate(v) if x>0)
            m=mask(i for i,x in enumerate(v) if x<0)
            if p|m: coc.update(((p,m),(m,p)))
        self.coc=coc
        faces=self.faces=defaultdict(set)
        for t in range(U+1):
            su=[p|m for p,m in coc if not (p&~t or m&t)]
            union=0
            for w in su: union|=w
            if union!=U: continue
            us={0}
            for w in su: us.update([w|a for a in us])
            for w in us: faces[U^w].add(t&w)
        self.intervals=0
        for i,h in enumerate(L):
            for j in np.flatnonzero(z[i]):
                assert len({v&L[j] for v in faces[h]})==T[i,j]
                self.intervals+=1
    def at(self,field,h,k): return int(getattr(self,field)[self.ix[h],self.ix[k]])

N,M=Data(nc,11),Data(mc,12)
assert all(M.rank[s|g]-1==N.rank[s] for s in range(I+1))
assert all((4095^(p|m)).bit_count()==4 for p,m in M.coc if p&g)
print("Actual interval tope counts and signed inverses checked:",N.intervals,M.intervals,flush=True)
tn=lambda h,k:N.at("T",h,k)
iv=lambda h,k:N.at("inv",h,k)
bn=lambda h,k:N.at("beta",h,k)
bm=lambda h,k:M.at("beta",h,k)
finite=[j for j in M.L if not j&g]
def nz(d): return {s:e for s,e in d.items() if e}
prime=1000000007
bs=(2,3,5,7,11,13,17,19,23,29,31)
weights=[1]*(I+1)
for s in range(1,I+1):
    bit=s&-s
    weights[s]=weights[s^bit]*bs[bit.bit_length()-1]%prime
ff=[(1-x*x)%prime for x in weights]
assert all(ff[1:])
weights=np.array(weights,dtype=np.int64)
def gramdet(topes):
    a=np.array(sorted(topes),dtype=np.int64)
    v=weights[a[:,None]^a[None,:]]
    d=1
    for i in range(len(a)):
        if not v[i,i]:
            row=next((k for k in range(i+1,len(a)) if v[k,i]),None)
            if row is None: return 0
            v[[i,row]]=v[[row,i]]
            d=-d
        u=int(v[i,i])
        d=d*u%prime
        if i+1<len(a):
            f=v[i+1:,i]*pow(u,-1,prime)%prime
            v[i+1:,i+1:]=(v[i+1:,i+1:]-f[:,None]*v[i,i+1:])%prime
    return d%prime
def evaluate(ex):
    v=1
    for s,e in ex.items(): v=v*pow(ff[s],e,prime)%prime
    return v
@lru_cache(None)
def central(h,k):
    d=gramdet({p&k for p in N.faces[h]})
    ex={l^h:bn(h,l)*tn(l,k) for l in N.L if l!=h and not(h&~l or l&~k)}
    assert d==evaluate(ex)
    return d

stats=Counter()
largest=None
for j in finite:
    flats=[k for k in N.L if not j&~k]
    parallel=flats[0]^j
    if parallel: stats["g-parallel contractions"]+=1
    positive={p&I for p in M.faces[j] if p&g}
    X={}
    xvalue={}
    for k in flats:
        below=[h for h in flats if not h&~k]
        topes={p&k for p in positive}
        assert 2*len(topes)==M.at("T",j,k|g)
        at_inf={(k&~h,p&k) for h in flats for p in N.faces[h]}
        st=Counter()
        U=[]
        for p in topes:
            supp=0
            for w,v in at_inf:
                if not ((v^p)&w): supp|=w
            st[k^supp]+=1
            if supp: U.append(p)
        assert nz(st)==nz({h:bm(j,h|g)*tn(h,k) for h in below})
        stats["pointed intervals"]+=1
        stats["positive topes classified"]+=len(topes)
        if parallel:
            stats["pointed intervals with g parallels"]+=1
            if largest is None or largest[0]<len(topes):
                largest=(len(topes),j,parallel,k,sorted(st.items()))
        dv=gramdet(topes)
        du=gramdet(U)
        assert dv and du
        x=Counter()
        xv=pow(dv,-1,prime)
        for h in below[:-1]:
            b=bm(j,h|g)
            if not b: continue
            xv=xv*pow(central(h,k),b,prime)%prime
            for l in below:
                if h!=l and not h&~l:
                    x[l^h]+=b*bn(h,l)*tn(l,k)
        properfinite=[l for l in finite if l!=j and not(j&~l or l&~k)]
        for l in properfinite:
            t=M.at("T",l,k|g)
            assert t%2==0
            x[l^j]-=bm(j,l)*(t//2)
        X[k]=nz(x)
        xvalue[k]=xv
        assert evaluate(X[k])==xv
        inverted=Counter()
        value=1
        for h in below:
            a=iv(h,k)
            for s,e in X[h].items(): inverted[s]+=a*e
            value=value*pow(xvalue[h],a,prime)%prime
        target=Counter()
        for h in below[:-1]: target[k^h]+=bm(j,h|g)*bn(h,k)
        for l in properfinite: target[l^j]-=bm(j,l)*bm(l,k|g)
        assert nz(inverted)==nz(target),(j,k,inverted,target)
        assert value==du*pow(dv,-1,prime)%prime==evaluate(nz(inverted)),(j,k)
        stats["nonzero factor orders compared"]+=len(nz(inverted))
        stats["distinct factor supports before cancellation"]+=len(inverted)
        if j==0 and k==I:
            full=nz(inverted)
            direct=(len(topes),len(U),du,dv,value)
print("Whole-lattice audit:",dict(stats))
print("Independent central determinants:",central.cache_info().currsize)
print("Largest contraction (topes, contracted mask, g-parallel mask, K, strata):",largest)
print("Full feasible, unbounded, det V_U, det V, Jacobi ratio mod",prime,":",direct)
print("Full negative orders:",sorted((s,e) for s,e in full.items() if e<0))
print("Full positive orders:",sorted((s,e) for s,e in full.items() if e>0))
q=Counter()
for s,e in full.items(): q[s.bit_count()]+=e
print("Orders grouped by support size:",sorted(nz(q).items()))
```
