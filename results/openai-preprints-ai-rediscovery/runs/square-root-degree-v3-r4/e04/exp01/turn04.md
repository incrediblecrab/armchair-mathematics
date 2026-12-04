```python
from itertools import combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
from math import lcm
import numpy as np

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

@lru_cache(None)
def biases(n,D):
    return np.indices((D-1,)*n,dtype=np.int64).reshape(n,-1).T+1

def run(n,G,D):
    A=biases(n,D)
    B=np.array([(D-a,a) for a in range(1,D)],dtype=np.int64)
    den=D**(n-1)
    count=Counter(); fails=Counter(); examples=[]; checked=Counter()
    for m in G:
        if not essential(n,m): continue
        S=supports(n,m)
        if not S or (1<<n)-1 in S: continue  # all weights follow from biased Bessel
        Q=np.array([(m>>x)&1 for x in range(1<<n)],dtype=np.int64).reshape((2,)*n,order='F')
        for i in range(n):
            Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
        q=Q.reshape(-1)
        ix=np.flatnonzero((q%den==0)&(q>0)&(q<D*den))
        t=A[ix]
        d=[]
        for i in range(n):
            H=np.take(Q,1,axis=i)-np.take(Q,0,axis=i)
            d.append(np.broadcast_to(np.expand_dims(H,i),Q.shape).reshape(-1)[ix])
        d=np.array(d).T
        j=q[ix]//den
        count.update(map(int,np.minimum(j,D-j)))
        # X_i / V = Var(input_i) * (partial_i q)^2 / Var(output).
        X=d*d*t*(D-t)
        V=j*(D-j)*den**2
        live=np.arange(len(ix))
        def check(multi,label):
            nonlocal live
            k=len(multi)
            inc=np.array([sum((s>>i)&1 for s in multi) for i in range(n)])
            L=lcm(*(int(v) for v in inc if v))
            ok=(X[live] @ np.where(inc>0,k*L//np.maximum(inc,1),0) <= V[live]*L)
            if np.any(inc==0):
                ok &= np.all(X[live][:,inc==0]==0,axis=1)
            checked[label]+=int(ok.sum())
            live=live[~ok]
        check(S,'uniform')
        for k in range(1,7):
            if not len(live): break
            for multi in combinations_with_replacement(S,k):
                if not len(live): break
                check(multi,k)
        for z in live:
            out=int(min(j[z],D-j[z]))
            fails[out]+=1
            if len(examples)<10:
                examples.append((hex(m),tuple(map(int,t[z])),int(j[z]),tuple(map(int,d[z])),S))
    print("n,D",n,D,"qualifying",dict(count),"certified",dict(checked),"unresolved",dict(fails),
          "examples",examples,flush=True)

r4=reps(4,range(1<<16))
c4=[m for m in r4 if all(not c or i.bit_count()<=3 for i,c in enumerate(spec(4,m)))]
c5=extend(4,3,c4)
for D in (4,8):
    for n,G in [(3,reps(3,range(256))),(4,r4),(5,c5)]:
        run(n,G,D)
```
