```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from operator import itemgetter
from fractions import Fraction
from collections import Counter
from math import comb, prod
from time import monotonic
import numpy as np

I = tuple(range(4))
pairs = tuple(combinations(I, 2))
def masks(indices):
    return tuple(sum(1 << i for j,i in enumerate(indices) if s >> j & 1)
                 for s in range(1 << len(indices)))

perms = [(pi, itemgetter(*pi), itemgetter(*masks(pi))) for pi in permutations(I)]
adj = [[(n,next(iter(set(e)&set(f)))) for n,f in enumerate(pairs[:j])
        if set(e)&set(f)] for j,e in enumerate(pairs)]

@lru_cache(None)
def parts(n,k):
    if k==1:
        return [(n,)]
    return [(v,)+u for v in range(n+1) for u in parts(n-v,k-1)]

def tight(h):
    for d in combinations_with_replacement(range(h+1),4):
        stab=[(P,Q) for pi,P,Q in perms if P(d)==d]
        ub={e:min(h,d[e[0]]+d[e[1]]) for e in pairs}
        lb=[max(d[i],d[j],*(h+d[v]-ub[tuple(sorted((v,w)))]
                                for v in (i,j) for w in I if w not in (i,j)))
            for i,j in pairs]
        if any(l>ub[e] for l,e in zip(lb,pairs)):
            continue
        p=[h]*16
        p[0]=0
        for i in I:
            p[1<<i]=d[i]
        def fill(vals):
            j=len(vals)
            if j==6:
                q=tuple(p)
                aut=[]
                for P,Q in stab:
                    im=Q(q)
                    if im<q:
                        return
                    if im==q:
                        aut.append(P)
                yield q,aut
                return
            i,k=pairs[j]
            lower=max([lb[j]]+[h+d[v]-vals[n] for n,v in adj[j]])
            for b in range(lower,ub[i,k]+1):
                p[(1<<i)|(1<<k)]=b
                yield from fill(vals+(b,))
        yield from fill(())

@lru_cache(None)
def modular(a):
    return tuple(sum(a[i] for i in I if s>>i&1) for s in range(16))

def tables(r):
    for h in range(r+1):
        for q,aut in tight(h):
            for a in parts(r-h,4):
                if all(P(a)>=a for P in aut):
                    yield tuple(map(int.__add__,q,modular(a)))

@lru_cache(None)
def cuts(m):
    return [(T,A,C,masks(A),masks(C),tuple((C+A).index(i) for i in range(m)))
            for T in range((1<<m)-1)
            for A in [tuple(i for i in range(m) if T>>i&1)]
            for C in [tuple(i for i in range(m) if not T>>i&1)]]

@lru_cache(maxsize=4000)
def groups(rc,dc):
    upper=tuple(rc[1<<i] for i in range(len(dc)))
    if not all(upper):
        return ()
    coord=np.indices(upper)
    ok=np.ones(upper,dtype=bool)
    for s in range(1,len(rc)):
        if s.bit_count()>1:
            ok &= sum(coord[i] for i in range(len(dc)) if s>>i&1)<rc[s]
    pos=np.where(ok)
    ix=np.ravel_multi_index(pos,dc)
    j=sum(pos)
    return tuple((int(k),ix[j==k]) for k in np.unique(j))

def engine(r):
    D=(r-1)//2
    bits=4+4*r+r*(8*r).bit_length()
    B=1<<bits
    L=[1,1]
    for _ in range(2,r+1):
        L.append(L[-1]-B*L[-2])
    @lru_cache(maxsize=4000)
    def split(qa,rc,dc,ell,top):
        groups_j=groups(rc,dc)
        if not groups_j:
            return None
        da=tuple(qa[1<<i] for i in range(len(qa).bit_length()-1))
        buf=np.zeros((prod(dc),prod(da)),dtype=object)
        for j,ix in groups_j:
            val=0
            for k in range(ell+1):
                gap=rc[-1]+ell-j-k
                assert gap>0
                val=val+((-1)**(gap+1)*comb(ell,k)*L[gap-int(top)])*lower(qa,j+k)
            buf[ix,:]=np.asarray(val,dtype=object).reshape(1,-1)
        return buf.reshape(dc+da)
    def build(q,ell,top):
        m=len(q).bit_length()-1
        d=tuple(q[1<<i] for i in range(m))
        a=np.zeros(d,dtype=object)
        if not m and not ell:
            a[...]=1
        for k in range(ell):
            h=ell-k
            a+=((-1)**(h+1)*comb(ell,k)*L[h])*lower(q,k)
        for T,A,C,am,cm,perm in cuts(m):
            rc=tuple(q[T|c]-q[T] for c in cm)
            if any(rc[1<<i]==0 for i in range(len(C))):
                continue
            b=split(tuple(q[c] for c in am),rc,tuple(d[i] for i in C),ell,top)
            if b is not None:
                a+=b.transpose(perm)
        return a
    @lru_cache(maxsize=4000)
    def lower(q,ell):
        return build(q,ell,False)
    def run(p):
        active=tuple(sorted((i for i in I if p[1<<i]),key=lambda i:p[1<<i]))
        a=build(tuple(p[c] for c in masks(active)),0,True)
        d=a.shape
        for i,t in enumerate(d):
            u=a.swapaxes(0,i)
            v=u.copy()
            for s in range(t):
                for j in range(s+1,t):
                    v[s]+=comb(t,j-s)*u[j]
            a=v.swapaxes(0,i)
        y=a.ravel()
        idx=np.flatnonzero(y!=0)
        y=y[idx]
        W=np.empty((len(idx),D+1),dtype=object)
        for j in range(D+1):
            nxt=(y+(B>>1))>>bits
            W[:,j]=y-(nxt<<bits)
            y=nxt
        assert idx[0]==0 and not np.any(y)
        return W
    return run

# All entries are checked exactly. Try alternate separators only if the
# first choice fails; failure of this certificate is not failure of H*.
def passes(W,ts):
    if min(W[:,0])<0 or min(W[:,-1])<0 or min(W[0,0],W[0,-1])<=0:
        return False
    for j,t in enumerate(ts,1):
        n,b=-t.numerator,t.denominator
        y=W[:,-1].copy()
        power=1
        for col in reversed(range(W.shape[1]-1)):
            power*=b
            y=n*y+power*W[:,col]
        if j%2:
            y=-y
        if min(y)<0 or y[0]<=0:
            return False
    return True

def violates(p):
    def mi(i,j,s):
        return p[s|i]+p[s|j]-p[s]-p[s|i|j]
    for i,j in combinations((1,2,4,8),2):
        k,l=sorted({1,2,4,8}-{i,j})
        if mi(i,j,0)>mi(i,j,k)+mi(i,j,l)+mi(k,l,0):
            return True
    return False

V=(0,2,2,3,2,3,3,4,2,3,3,4,4,4,4,4)
assert tuple(engine(4)(V)[0])==(30,150)
start=monotonic()
for r,points in [(5,["1/4"]),(6,["1/8"]),(7,["1/16","1"]),(8,["1/32","1/3"])]:
    ts=tuple(map(Fraction,points))
    run=engine(r)
    count=bad=viol=nz=0
    byactive=Counter()
    complete=True
    for p in tables(r):
        if monotonic()-start>235:
            complete=False
            break
        W=run(p)
        count+=1
        viol+=violates(p)
        nz+=len(W)
        byactive[sum(p[1<<i]>0 for i in I)]+=1
        if not passes(W,ts):
            bad+=1
            if bad<=2:
                print("separator miss (not a counterexample)",r,p,flush=True)
        if count==1:
            assert all(p[a]<=p[a|b] and p[a]+p[b]>=p[a&b]+p[a|b]
                       for a in range(16) for b in range(16))
    print("rank",r,"complete",complete,"tables",count,
          "by active class count",sorted(byactive.items()),"Ingleton violating",viol,
          "nonzero weights",nz,"separators z=-t",points,"misses",bad,
          "elapsed",round(monotonic()-start,1),flush=True)
    if complete:
        assert viol=={5:5,6:26,7:99,8:344}[r]
    if not complete:
        break
```
