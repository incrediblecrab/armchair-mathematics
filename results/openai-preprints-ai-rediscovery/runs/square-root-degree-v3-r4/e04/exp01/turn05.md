```python
from functools import lru_cache
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import minimize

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

def supports(n,m):
    S=[s for s,c in enumerate(spec(n,m)) if c and s]
    return tuple(s for s in S if not any(t!=s and t&s==s for t in S))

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
def shape(S,t,k):
    masks=[sum(1<<i for i,b in enumerate(t) if b==a) for a in range(1,k+1)]
    return maximal({tuple((s&mask).bit_count() for mask in masks) for s in S})

def rows(n,G,D):
    A=np.indices((D-1,)*n,dtype=np.int64).reshape(n,-1).T+1
    types=np.minimum(A,D-A)
    den=D**(n-1)
    B=np.array([(D-a,a) for a in range(1,D)],dtype=np.int64)
    R=Counter(); ex={}
    for m in G:
        if not essential(n,m): continue
        S=supports(n,m)
        if not S or (1<<n)-1 in S: continue
        Q=np.array([(m>>x)&1 for x in range(1<<n)],dtype=np.int64).reshape((2,)*n,order='F')
        for i in range(n):
            Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
        q=Q.reshape(-1)
        ix=np.flatnonzero((q%den==0)&(q>0)&(q<D*den))
        t=types[ix]
        d=[]
        for i in range(n):
            H=abs(np.take(Q,1,axis=i)-np.take(Q,0,axis=i))
            d.append(np.broadcast_to(np.expand_dims(H,i),Q.shape).reshape(-1)[ix])
        d=np.array(d).T
        sums=np.stack([(d*(t==b)).sum(axis=1) for b in range(1,D//2+1)],axis=1)
        j=np.minimum(q[ix]//den,D-q[ix]//den)
        for z,r in enumerate(ix):
            key=(int(j[z]),tuple(map(int,sums[z])),shape(S,tuple(map(int,t[z])),D//2))
            R[key]+=1
            if key not in ex: ex[key]=(hex(m),tuple(map(int,A[r])))
    return R,ex

# X_b = b(D-b) times the squared sum of the unsigned derivative numerators
# for inputs of type b. V = j(D-j)*den². For a mixture of monomial profiles
# with mean u, sum X_b/u_b <= V is an upper certificate for every weight.
# A converse *lower* certificate is (sum X_b/u_b)^2 > V max_h sum h_b X_b/u_b²:
# use type weights proportional to X_b/u_b², zero on inactive types (or take a limit).
@lru_cache(None)
def solve(X,V,H):
    def check(counts):
        k=sum(counts)
        U=tuple(sum(c*h[b] for c,h in zip(counts,H)) for b in range(len(X)))
        if min(U)==0: return None
        L=lcm(*U)
        T=sum(x*(L//u) for x,u in zip(X,U))
        if k*T<=L*V: return ('upper',None)
        Z=max(sum(hb*x*(L//u)**2 for hb,x,u in zip(h,X,U)) for h in H)
        if T*T>V*Z:
            return ('lower',(F(T*T,V*Z),U))
        return None
    h=len(H)
    res=check((1,)*h)
    if res: return res
    for k in range(1,5):
        for inds in combinations_with_replacement(range(h),k):
            counts=tuple(inds.count(i) for i in range(h))
            res=check(counts)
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
    return ('unknown',float(ans.fun))

r4=reps(4,range(1<<16))
c4=[m for m in r4 if all(not c or i.bit_count()<=3 for i,c in enumerate(spec(4,m)))]
c5=extend(4,3,c4)
D=8
for n,G in [(3,reps(3,range(256))),(4,r4),(5,c5)]:
    R,ex=rows(n,G,D)
    counts=Counter(); nr=Counter(); worst={}; unknown=[]
    for row,mult in R.items():
        j,s,H=row
        I=[i for i,x in enumerate(s) if x]
        if I:
            X=tuple((i+1)*(D-i-1)*s[i]**2 for i in I)
            V=j*(D-j)*D**(2*n-2)
            hh=maximal({tuple(h[i] for i in I) for h in H})
            tag,info=solve(X,V,hh)
        else: tag,info='upper',None
        counts[tag]+=mult; nr[tag]+=1
        if tag=='lower' and (j not in worst or info[0]>worst[j][0]):
            worst[j]=(info[0],ex[row],s,H,info[1])
        if tag=='unknown' and len(unknown)<5: unknown.append((ex[row],row,info))
    print("eighths n",n,"assignments",counts,"distinct rows",nr,
          "strongest exact lower certificates by output",worst,"unresolved examples",unknown,flush=True)
```
