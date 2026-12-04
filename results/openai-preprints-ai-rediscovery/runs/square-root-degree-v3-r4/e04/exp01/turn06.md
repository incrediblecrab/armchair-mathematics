```python
from functools import lru_cache
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import minimize

# Look for a common potential v_j = sqrt(W_j w_j), varying W away from
# Bernoulli variance. Include full-support gates: Bessel with the *old*
# potential does not automatically certify them with the new one.
@lru_cache(None)
def coord(n):
    return [sum(1<<x for x in range(1<<n) if (x>>i)&1) for i in range(n)]

def orbit(n,m):
    full=(1<<(1<<n))-1
    c=coord(n); low=full^c[0]
    swaps=[(c[i]&~c[i+1],1<<i) for i in range(n-1)]
    seen={m}; todo=[m]
    while todo:
        t=todo.pop()
        v=[t^full,((t&low)<<1)|((t>>1)&low)]
        for mask,k in swaps:
            z=(t^(t>>k))&mask
            v.append(t^z^(z<<k))
        for s in v:
            if s not in seen:
                seen.add(s); todo.append(s)
    return seen

def reps(n,masks):
    rem=set(masks); out=[]
    while rem:
        o=orbit(n,rem.pop())
        rem.difference_update(o); out.append(min(o))
    return sorted(out)

def spec(n,m):
    a=[(m>>x)&1 for x in range(1<<n)]
    for i in range(n):
        k=1<<i
        for x in range(1<<n):
            if x&k: continue
            u,v=a[x],a[x+k]
            a[x],a[x+k]=u+v,u-v
    return a

def essential(n,m):
    return all((m^(m>>(1<<i)))&~c&((1<<(1<<n))-1) for i,c in enumerate(coord(n)))

def extend(n,d,prev):
    top=[x for x in range(1<<n) if x.bit_count()==d]
    buckets=defaultdict(list)
    def key(m):
        a=spec(n,m)
        return tuple(a[i] for i in top)
    for m in prev:
        for t in orbit(n,m):
            buckets[key(t)].append(t)
    return reps(n+1,(m|(t<<(1<<n)) for m in prev for t in buckets[key(m)]))

def maximal(H):
    return tuple(sorted(h for h in H if not any(h!=g and all(x<=y for x,y in zip(h,g)) for g in H)))

@lru_cache(None)
def shape(S,t,I):
    masks=[sum(1<<i for i,b in enumerate(t) if b==a) for a in I]
    return maximal({tuple((s&mask).bit_count() for mask in masks) for s in S})

D=8
def collect(n,G,R,ex):
    A=np.indices((7,)*n,dtype=np.int64).reshape(n,-1).T+1
    typ=np.minimum(A,8-A)
    den=8**(n-1)
    B=np.array([(8-a,a) for a in range(1,8)],dtype=np.int64)
    for m in G:
        if not essential(n,m): continue
        S=[s for s,c in enumerate(spec(n,m)) if s and c]
        S=tuple(s for s in S if not any(t!=s and t&s==s for t in S))
        Q=np.array([(m>>x)&1 for x in range(1<<n)],dtype=np.int64).reshape((2,)*n,order='F')
        for i in range(n):
            Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
        q=Q.reshape(-1)
        ix=np.flatnonzero((q%den==0)&(q>0)&(q<8*den))
        t=typ[ix]
        d=[]
        for i in range(n):
            H=abs(np.take(Q,1,axis=i)-np.take(Q,0,axis=i))
            d.append(np.broadcast_to(np.expand_dims(H,i),Q.shape).reshape(-1)[ix])
        d=np.array(d).T
        sums=np.stack([(d*(t==b)).sum(axis=1) for b in range(1,5)],axis=1)
        j=np.minimum(q[ix]//den,8-q[ix]//den)
        for z,r in enumerate(ix):
            s=tuple(map(int,sums[z]))
            I=tuple(b for b in range(1,5) if s[b-1])
            H=shape(S,tuple(map(int,t[z])),I)
            g=int(np.gcd.reduce([den,*s]))
            row=(int(j[z]),tuple((i,s[i-1]//g) for i in I),H,den//g)
            R[row]+=1
            if row not in ex: ex[row]=(n,hex(m),tuple(map(int,A[r])))

@lru_cache(None)
def solve(X,V,H):
    if not X: return True,1
    def check(counts):
        k=sum(counts)
        U=tuple(sum(c*h[b] for c,h in zip(counts,H)) for b in range(len(X)))
        if min(U)==0: return None
        L=lcm(*U)
        T=sum(x*(L//u) for x,u in zip(X,U))
        if k*T<=L*V: return True,1
        Z=max(sum(hb*x*(L//u)**2 for hb,x,u in zip(h,X,U)) for h in H)
        if T*T>V*Z: return False,Fraction(T*T,V*Z)
        return None
    h=len(H)
    res=check((1,)*h)
    if res: return res
    for k in range(1,5):
        for inds in combinations_with_replacement(range(h),k):
            res=check(tuple(inds.count(i) for i in range(h)))
            if res: return res
    a=np.array(X,dtype=float)/V
    M=np.array(H,dtype=float)
    def fun(y):
        u=np.maximum(y@M,1e-12)
        return np.sum(a/u), -(M@(a/u**2))
    ans=minimize(fun,np.ones(h)/h,jac=True,bounds=[(0,1)]*h,
                 constraints=[dict(type='eq',fun=lambda y:y.sum()-1,jac=lambda y:np.ones(h))],
                 method='SLSQP',options={'ftol':1e-14,'maxiter':250})
    for k in (8,16,32,64,256,1024,10**5,10**8,10**12):
        counts=tuple(max(0,round(float(z)*k)) for z in ans.x)
        if sum(counts):
            res=check(counts)
            if res: return res
    return None,float(ans.fun)

r4=reps(4,range(1<<16))
c4=[m for m in r4 if all(not c or i.bit_count()<=3 for i,c in enumerate(spec(4,m)))]
c5=extend(4,3,c4)
R=Counter(); ex={}
for n,G in [(1,[1]),(2,reps(2,range(16))),(3,reps(3,range(256))),(4,r4),(5,c5)]:
    collect(n,G,R,ex)
print("rows including full supports",len(R),"assignments",sum(R.values()),flush=True)
for W in [(5,10,14,16),(5,10,13,14),(6,11,14,16),(6,11,15,16),(35,64,86,96)]:
    count=Counter(); worst={}; unknown=[]
    for row,mult in R.items():
        j,s,H,den=row
        ok,ratio=solve(tuple(W[i-1]*a*a for i,a in s),W[j-1]*den**2,H)
        count[ok]+=mult
        if ok is False and (j not in worst or ratio>worst[j][0]):
            worst[j]=(ratio,ex[row],row)
        if ok is None and len(unknown)<3: unknown.append((ex[row],row,ratio))
    print("potential",W,"assignments",dict(count),"strongest exact obstructions",worst,
          "undecided",unknown,flush=True)
    if len(count)==1 and True in count: break
```
