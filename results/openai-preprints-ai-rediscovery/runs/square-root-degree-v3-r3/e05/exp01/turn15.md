```python
from fractions import Fraction as F
from itertools import product
from math import sqrt
from time import monotonic
import numpy as np
from threadpoolctl import threadpool_limits

# Search compound selector gates with heterogeneous internal biases.
# Each type has output probability r. Its children can independently
# choose their types, and a fresh selector interpolates between two
# branch outputs to restore r. Degree obeys D_next <= d*D + selector_cost.
rng = np.random.default_rng(15231)
half = np.unique(np.r_[0, 1/128, 1/64, np.arange(1,17)/32])
grid = np.r_[half, 1-half[-2::-1]]
J = len(half)
fold = np.minimum(np.arange(len(grid)), len(grid)-1-np.arange(len(grid)))

def tab(n, fn):
    return sum(int(fn(x)) << x for x in range(1 << n))

def grouped(t,x):
    return t >> (9*(x&7).bit_count()+3*((x>>3)&3).bit_count()+
                 ((x>>5)&3).bit_count()) & 1

def nine(x):
    p,t=x>>7&1,x>>8&1
    return p ^ grouped(0x9fc020100 if p==t else 0xfeed36805,(x&127)^(127*p))

layers=[set() for _ in range(10)]
for n,t in [(9,tab(9,nine)),(7,tab(7,lambda x:grouped(0x9fc020100,x))),
            (7,tab(7,lambda x:grouped(0xfeed36805,x))),(6,0x7ff8eca8eac8e001),
            (5,0x7eeefac0),(4,0x5cc0),(3,0xe8)]:
    layers[n].add(t)
for n in range(2,6):
    for k in range(1,n+1):
        layers[n].add(tab(n,lambda x:x.bit_count()>=k))
for n in range(9,0,-1):
    for t in layers[n]:
        for i,b in product(range(n),range(2)):
            lo=(1<<i)-1
            layers[n-1].add(tab(n-1,lambda x:t>>((x&lo)+2*(x&~lo)+(b<<i))&1))

gates={}
for n,ts in enumerate(layers):
    if not n:continue
    for t in sorted(ts):
        f=np.array([1-2*(t>>x&1) for x in range(1<<n)])
        w=f.copy()
        for i in range(n):
            a=w.reshape(-1,2,1<<i)
            u=a[:,0].copy();v=a[:,1].copy()
            a[:,0]=u+v;a[:,1]=u-v
        nz=np.flatnonzero(w)
        if int(np.bitwise_or.reduce(nz)) != (1<<n)-1:continue
        d=max(int(s).bit_count() for s in nz)
        if d>5:continue
        # A lossy diversity key, used only to sample constructions.
        key=(n,d,tuple(sorted((int(s).bit_count(),abs(int(w[s]))) for s in nz)),
             tuple(sorted(tuple(sorted((int(s).bit_count(),abs(int(w[s])))
                   for s in nz if s>>i&1)) for i in range(n))))
        gates.setdefault(key,(d,n,t))

def setup(n,t):
    # At fixed other probabilities, both output and all other partials
    # are affine in the updated coordinate. Precompute both endpoints.
    out=[]
    for i in range(n):
        X=np.arange(1<<(n-1))
        lo=(1<<i)-1
        Y=(X&lo)+2*(X&~lo)
        y=np.array([t>>int(x)&1 for x in Y],float)
        z=np.array([t>>int(x+(1<<i))&1 for x in Y],float)
        a=[y,z-y]
        for j in range(n-1):
            mask=1<<j
            dy=y[X|mask]-y[X&~mask]
            dz=z[X|mask]-z[X&~mask]
            a.extend([dy,dz-dy])
        out.append(np.array(a))
    return out

def stats(n,arr,ii,i):
    ix=[j for j in range(n) if j!=i]
    b=grid[ii[:,ix]]
    weights=np.ones((len(ii),1))
    for j in range(n-1):
        weights=np.concatenate([weights*(1-b[:,j,None]),weights*b[:,j,None]],axis=1)
    h=weights@arr[i].T
    return ix,h[:,0],h[:,1],h[:,2::2],h[:,3::2]

def optimize(n,t,arr,V,slopes):
    B=len(slopes)
    ii=rng.integers(len(grid),size=(B,n))
    # Also start from homogeneous and two-bank assignments.
    for j in range(B//2):
        a,b=rng.integers(len(grid),size=2)
        ii[j]=np.where(rng.random(n)<.5,a,b)
        if j%2:ii[j]=rng.integers(len(grid))
    for sweep in range(5):
        changed=0
        for i in rng.permutation(n):
            ix,q0,dq,di,ddi=stats(n,arr,ii,i)
            reward=np.abs(dq[:,None])*V[fold][None,:]-slopes[:,None]*(
                   q0[:,None]+dq[:,None]*grid)
            for k,j in enumerate(ix):
                reward+=V[fold[ii[:,j]],None]*np.abs(di[:,k,None]+ddi[:,k,None]*grid)
            choose=reward.argmax(axis=1)
            better=reward[np.arange(B),choose]>reward[np.arange(B),ii[:,i]]+1e-13
            changed+=sum(better)
            ii[better,i]=choose[better]
        if not changed:break
    ix,q0,dq,di,ddi=stats(n,arr,ii,0)
    q=q0+grid[ii[:,0]]*dq
    g=np.column_stack([np.abs(dq),np.abs(di+ddi*grid[ii[:,0],None])])
    W=np.zeros((B,J))
    for i in range(n):
        W[np.arange(B),fold[ii[:,i]]]+=g[:,i]
    return np.minimum(q,1-q),W,ii

def upper(q,y):
    # Complementing the output permits the largest gain at q=1/2.
    k=int(y.argmax())
    q=np.r_[q,.5]; y=np.r_[y,y[k]]
    order=np.lexsort((-y,q))
    order=order[np.r_[True,q[order[1:]]!=q[order[:-1]]]]
    h=[]
    for i in order:
        while len(h)>1:
            a,b=h[-2:]
            if (y[b]-y[a])*(q[i]-q[b])>(y[i]-y[b])*(q[b]-q[a])+1e-16:break
            h.pop()
        h.append(i)
    return q[h],y[h],[k if i==len(q)-1 else i for i in h]

def run(d,seconds):
    start=monotonic()
    pool=[(n,t,setup(n,t)) for dd,n,t in gates.values() if dd<=d]
    V=np.sqrt(half*(1-half)); V/=V[-1]
    bank={}
    for i,p in enumerate(half):
        row=np.zeros(J);row[i]=1
        bank[(1,2,(i,))]=(p,row)
    slope0=np.geomspace(.04,90,27)
    for it in range(35):
        build=it<8 or it%4==0
        if build:
            slopes=np.r_[0.,slope0,-slope0]
            if it:
                edge=np.diff(V)/np.diff(half)
                slopes=np.r_[slopes,edge,-edge]
            for n,t,arr in pool:
                q,w,ii=optimize(n,t,arr,V,slopes)
                for x,y,s in zip(q,w,ii):
                    bank.setdefault((n,t,tuple(map(int,s))),(float(x),y.copy()))
        keys=list(bank)
        vals=list(bank.values())
        q=np.array([v[0] for v in vals]);W=np.array([v[1] for v in vals])
        xx,yy,ids=upper(q,W@V)
        nxt=np.interp(half,xx,yy)
        ratios=nxt[1:]/V[1:]
        low,high=ratios.min(),ratios.max()
        if it in (0,3,7,15,34) or low>sqrt(d):
            print("d,step,gates,policies,one-step ratio range:",d,it+1,len(pool),len(bank),
                  round(low,8),round(high,8),flush=True)
        if low>sqrt(d)+1e-7:
            # Rational subeigenvector check. q and each partial are
            # dyadic of denominators dividing 128^d and 128^(d-1).
            v=[F(round(x*10**9),10**9) for x in V]
            verified=[]
            for j in range(1,J):
                k=np.searchsorted(xx,half[j],side='left')-1
                k=max(0,min(k,len(xx)-2))
                a,b=ids[k:k+2]
                qa=F(round(xx[k]*128**d),128**d)
                qb=F(round(xx[k+1]*128**d),128**d)
                lam=(F(float(half[j]))-qa)/(qb-qa)
                def score(h):
                    return sum(F(round(s*128**(d-1)),128**(d-1))*u for s,u in zip(W[h],v))
                g=(1-lam)*score(a)+lam*score(b)
                assert 0<=lam<=1 and g>0 and g*g>d*v[j]*v[j]
                verified.append((j,keys[a],keys[b],str(lam),str(g)))
            print("RATIONAL MULTITYPE GAIN CERTIFICATE",d,list(map(str,v)),verified,flush=True)
            return
        V=nxt/nxt[-1]
        if monotonic()-start>seconds and it>=2:break
    print("final sampled normalized lower/upper ratios",d,low/sqrt(d),high/sqrt(d),
          "value profile",np.round(V,4).tolist(),flush=True)

with threadpool_limits(limits=1):
    for d in (3,4,5):run(d,78)
```
