```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from operator import itemgetter
from fractions import Fraction
from math import comb, prod
from time import monotonic
import numpy as np
import sympy as sp

# Rank nine is the first quartic-gamma case. Test all tables, including the
# Ingleton-satisfying ones, at pairs of separators to measure actual clearance.
r = 9
I = tuple(range(4))
edges = tuple(combinations(I, 2))

def masks(a):
    return tuple(sum(1 << v for j,v in enumerate(a) if s >> j & 1)
                 for s in range(1 << len(a)))

actions = [(itemgetter(*pi), itemgetter(*masks(pi))) for pi in permutations(I)]
adj = [[(n,next(iter(set(e)&set(f)))) for n,f in enumerate(edges[:j])
        if set(e)&set(f)] for j,e in enumerate(edges)]

@lru_cache(None)
def parts(n,k):
    if k==1:
        return [(n,)]
    return [(v,)+u for v in range(n+1) for u in parts(n-v,k-1)]

@lru_cache(None)
def mod(a):
    return tuple(sum(a[i] for i in I if s>>i&1) for s in range(16))

def tight(h):
    for d in combinations_with_replacement(range(h+1),4):
        stab=[(P,Q) for P,Q in actions if P(d)==d]
        ub={e:min(h,d[e[0]]+d[e[1]]) for e in edges}
        lb=[max(d[i],d[j],*(h+d[v]-ub[tuple(sorted((v,w)))]
                                for v in (i,j) for w in I if w not in (i,j)))
            for i,j in edges]
        if any(l>ub[e] for l,e in zip(lb,edges)):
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
            i,k=edges[j]
            lower=max([lb[j]]+[h+d[v]-vals[n] for n,v in adj[j]])
            for b in range(lower,ub[i,k]+1):
                p[(1<<i)|(1<<k)]=b
                yield from fill(vals+(b,))
        yield from fill(())

def tables(h):
    for q,aut in tight(h):
        for a in parts(r-h,4):
            if all(P(a)>=a for P in aut):
                yield tuple(map(int.__add__,q,mod(a)))

@lru_cache(None)
def cuts(m):
    return [(T,A,C,masks(A),masks(C),tuple((C+A).index(i) for i in range(m)))
            for T in range((1<<m)-1)
            for A in [tuple(i for i in range(m) if T>>i&1)]
            for C in [tuple(i for i in range(m) if not T>>i&1)]]

@lru_cache(maxsize=5000)
def groups(rc,dc):
    upper=tuple(rc[1<<i] for i in range(len(dc)))
    coord=np.indices(upper)
    ok=np.ones(upper,dtype=bool)
    for s in range(1,len(rc)):
        if s.bit_count()>1:
            ok &= sum(coord[i] for i in range(len(dc)) if s>>i&1)<rc[s]
    pos=np.where(ok)
    ix=np.ravel_multi_index(pos,dc)
    j=sum(pos)
    return tuple((int(k),ix[j==k]) for k in np.unique(j))

# Pack signed polynomial coefficients at B. Each shifted coefficient is
# a finite difference of order <=4r of a gamma coefficient <=(8r)^r.
bits=4+4*r+r*(8*r).bit_length()
B=1<<bits
L=[1,1]
for _ in range(2,r+1):
    L.append(L[-1]-B*L[-2])

@lru_cache(maxsize=5000)
def split(qa,rc,dc,ell,top):
    da=tuple(qa[1<<i] for i in range(len(qa).bit_length()-1))
    buf=np.zeros((prod(dc),prod(da)),dtype=object)
    for j,ix in groups(rc,dc):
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
        if all(rc[1<<i]>0 for i in range(len(C))):
            a+=split(tuple(q[c] for c in am),rc,tuple(d[i] for i in C),
                     ell,top).transpose(perm)
    return a

@lru_cache(maxsize=5000)
def lower(q,ell):
    return build(q,ell,False)

def weights(p):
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
    W=np.empty((len(idx),5),dtype=object)
    for j in range(5):
        nxt=(y+(B>>1))>>bits
        W[:,j]=y-(nxt<<bits)
        y=nxt
    assert idx[0]==0 and not np.any(y)
    return active,d,idx,W

def literal(p,n):
    # Z_ij counts superflats of orbit j containing one fixed flat of orbit i.
    # (Z^-1)_ij = Z_ij*mu(i,j); this folds the literal Mobius and K recurrences.
    d=tuple(p[1<<i] for i in I)
    c=np.indices(tuple(v+1 for v in d))
    h=np.full(c.shape[1:],p[-1],dtype=int)
    for s in range(16):
        h=np.minimum(h,p[s]+sum(c[i] for i in I if not s>>i&1))
    ok=np.ones(h.shape,dtype=bool)
    for i in I:
        u=h.swapaxes(0,i)
        ok.swapaxes(0,i)[:-1] &= u[1:]>u[:-1]
    types=sorted((int(h[w]),tuple(n[i] if w[i]==d[i] else int(w[i]) for i in I))
                 for w in zip(*np.where(ok)))
    ranks=[v for v,w in types]
    upper=[]
    for i,(v,w) in enumerate(types):
        upper.append([(j,prod(comb(N-a,b-a) for N,a,b in zip(n,w,u)))
                      for j,(_,u) in enumerate(types) if j>i and
                      all(a<=b for a,b in zip(w,u))])
    X=1<<(r+1+r*(sum(n)+1).bit_length())
    xp=[X**g for g in range(r+1)]
    H=[0]*len(types)
    H[-1]=1
    for i in reversed(range(len(types)-1)):
        mu=[0]*len(types)
        chi=[0]*len(types)
        mu[i]=1
        for k in range(i,len(types)):
            if not mu[k]:
                continue
            term=mu[k]*xp[ranks[k]-ranks[i]]
            chi[k]+=term
            for j,m in upper[k]:
                mu[j]-=mu[k]*m
                chi[j]+=term*m
        for j,_ in upper[i]:
            kernel=(-1)**(ranks[j]-ranks[i])*chi[j]
            div,rem=divmod(kernel,X-1)
            assert rem==0
            H[i]+=div*H[j]
    y=H[0]
    coeff=[]
    for j in range(r):
        y,b=divmod(y,X)
        coeff.append(b)
    assert y==0
    return tuple(coeff), tuple(sum(prod(comb(N,a) for N,a in zip(n,w))
                                        for v,w in types if v==k) for k in range(r+1))

V=(0,2,2,3,2,3,3,4,2,3,3,4,4,4,4,4)
p=tuple(V[s]+min(2,(s&13).bit_count())+min(2,(s&14).bit_count())+int(bool(s&1))
        for s in range(16))
n=tuple(p[1<<i]+e for i,e in enumerate((2,0,9,23)))
active,d,idx,W=weights(p)
c=np.ones(len(idx),dtype=object)
for i,t,j in zip(active,d,np.unravel_index(idx,d)):
    c*=np.array([comb(n[i]-t,s) if s<=n[i]-t else 0 for s in range(t)],dtype=object)[j]
g=tuple(map(int,c@W))
H,counts=literal(p,n)
assert H==tuple(sum(v*comb(8-2*j,i-j) for j,v in enumerate(g) if j<=i<=8-j)
                for i in range(9))
x=sp.Symbol("x")
f=sp.Poly.from_list(H[::-1],x,domain=sp.QQ).sqf_part()
seq=f.sturm()
def var(vals):
    v=[sp.sign(a) for a in vals if a]
    return sum(a!=b for a,b in zip(v,v[1:]))
print("Independent asymmetric rank-9 checkpoint: p,n",p,n,"flats",counts,
      "gamma",g,"H ascending",H,"sqf degree and variations",
      (f.degree(),var(q.LC()*(-1)**q.degree() for q in seq),
       var(q.eval(0) for q in seq),var(q.LC() for q in seq)),flush=True)

ts=tuple(map(Fraction,("1/64","1/32","1/8","1/4","3/4","3/2")))
E=np.array([[(-t.numerator)**j*t.denominator**(4-j)*sgn
             for t,sgn in zip(ts,(-1,-1,1,1,-1,-1))]
            for j in range(5)],dtype=np.int64)
lim=(2**63-1)//int(np.abs(E).sum(axis=0).max())
tot=nz=0
miss=np.zeros(len(ts),dtype=int)
first={}
start=monotonic()
for h in range(r+1):
    block=0
    finished=True
    for p in tables(h):
        if monotonic()-start>267:
            finished=False
            break
        _,_,_,W=weights(p)
        assert np.min(W[:,0])>=0 and np.min(W[:,-1])>=0 and min(W[0,0],W[0,-1])>0
        if max(W.max(),-W.min())<=lim:
            vals=W.astype(np.int64)@E
        else:
            vals=W@E.astype(object)
        bad=np.any(vals<0,axis=0)|(vals[0]<=0)
        if np.any(bad):
            for j in np.flatnonzero(bad):
                first.setdefault(str(ts[j]),p)
            miss+=bad
        tot+=1
        block+=1
        nz+=len(W)
    print("tight rank",h,"finished",finished,"block",block,"cumulative tables",tot,
          "nonzero weights",nz,"misses at",tuple(map(str,ts)),miss.tolist(),
          "elapsed",round(monotonic()-start,1),flush=True)
    if not finished:
        break
print("First band misses (not counterexamples):",first,flush=True)
```
