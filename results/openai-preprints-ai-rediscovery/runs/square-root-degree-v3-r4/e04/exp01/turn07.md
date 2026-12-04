```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, lcm, sqrt
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

# Distinguish the seven biases, including p and 1-p. First try the stronger
# certificate allowing a different weight at *every input*, even of equal bias.
W = (0,5,10,14,16,14,10,5)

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

@lru_cache(None)
def profiles(S,groups):
    H={tuple((s&g).bit_count() for g in groups) for s in S}
    return tuple(sorted(h for h in H if not any(h!=v and all(a<=b for a,b in zip(h,v)) for v in H)))

@lru_cache(None)
def cert(X,V,H):
    if not X: return 'upper'
    if len(H)==1:
        return 'upper' if sum(Fraction(x,h) for x,h in zip(X,H[0]))<=V else 'lower'
    if len(H)==2 and max(map(max,H))==1:
        # Exact minimum: common cost plus (sqrt(left cost)+sqrt(right cost))².
        a=sum(x for x,u,v in zip(X,*H) if u>v)
        b=sum(x for x,u,v in zip(X,*H) if u<v)
        gap=V-sum(X)
        return 'upper' if gap>=0 and gap**2>=4*a*b else 'lower'
    def check(counts):
        k=sum(counts)
        U=[sum(c*h[i] for c,h in zip(counts,H)) for i in range(len(X))]
        if min(U)==0: return
        L=lcm(*U); inv=[L//u for u in U]
        T=sum(x*z for x,z in zip(X,inv))
        if k*T<=L*V: return 'upper'
        Z=max(sum(b*x*z*z for b,x,z in zip(h,X,inv)) for h in H)
        if T*T>V*Z: return 'lower'
    N=len(H)
    res=check((1,)*N)
    if res: return res
    for k in (1,2,3):
        for ix in combinations_with_replacement(range(N),k):
            res=check(tuple(ix.count(i) for i in range(N)))
            if res: return res
    M=np.array(H,dtype=float); a=np.array(X,dtype=float)/V
    def fun(y):
        u=np.maximum(y@M,1e-14)
        return np.sum(a/u), -(M@(a/u**2))
    ans=minimize(fun,np.ones(N)/N,jac=True,bounds=[(0,1)]*N,
                 constraints=[dict(type='eq',fun=lambda y:y.sum()-1,jac=lambda y:np.ones(N))],
                 method='SLSQP',options={'ftol':1e-14,'maxiter':150})
    for k in (8,32,128,1024,65536,10**8,10**12):
        counts=tuple(max(0,round(float(z)*k)) for z in ans.x)
        if sum(counts):
            res=check(counts)
            if res: return res
    return 'unknown'

def run(n,G):
    den=8**(n-1)
    A=np.indices((7,)*n,dtype=np.int64).reshape(n,-1).T+1
    B=np.array([(8-a,a) for a in range(1,8)],dtype=np.int64)
    tally=Counter(); ex={}
    for m in G:
        if not essential(n,m): continue
        S=[s for s,c in enumerate(spec(n,m)) if s and c]
        S=tuple(s for s in S if not any(t!=s and t&s==s for t in S))
        Q=np.array([(m>>x)&1 for x in range(1<<n)],dtype=np.int64).reshape((2,)*n,order='F')
        for i in range(n):
            Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
        q=Q.reshape(-1)
        ix=np.flatnonzero((q%den==0)&(q>0)&(q<8*den))
        d=[]
        for i in range(n):
            h=np.take(Q,1,axis=i)-np.take(Q,0,axis=i)
            d.append(np.broadcast_to(np.expand_dims(abs(h),i),Q.shape).reshape(-1)[ix])
        for r,di in zip(ix,np.array(d).T):
            t=tuple(map(int,A[r])); dd=tuple(map(int,di)); j=int(q[r]//den)
            V=W[j]*den**2
            def test(gs):
                X=tuple(W[t[(g&-g).bit_length()-1]]*
                        sum(dd[i] for i in range(n) if (g>>i)&1)**2 for g in gs)
                c=gcd(V,*X)
                return cert(tuple(x//c for x in X),V//c,profiles(S,gs))
            gs=tuple(1<<i for i in range(n) if dd[i])
            strong=test(gs)
            if strong=='upper': tag=(strong,'upper')
            else:
                # A zero derivative coordinate of the same type still contributes
                # to monomial cost, so retain it when forming a nonempty group.
                gs=tuple(sum(1<<i for i,b in enumerate(t) if b==a)
                         for a in sorted(set(t)) if any(b==a and d for b,d in zip(t,dd)))
                tag=(strong,test(gs))
            tally[tag]+=1
            if tag[0]!='upper' and tag not in ex: ex[tag]=(hex(m),t,j,dd,S)
    print("n",n,"(independent input weights, seven distinct type weights)",dict(tally),
          "first exceptions",ex,flush=True)

r4=reps(4,range(1<<16))
c4=[m for m in r4 if all(not c or i.bit_count()<=3 for i,c in enumerate(spec(4,m)))]
c5=extend(4,3,c4)
for n,G in [(1,[1]),(2,reps(2,range(16))),(3,reps(3,range(256))),(4,r4),(5,c5)]:
    run(n,G)
```
