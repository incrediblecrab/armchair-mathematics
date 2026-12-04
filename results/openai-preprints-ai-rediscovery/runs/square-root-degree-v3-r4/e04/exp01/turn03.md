```python
from itertools import product
from functools import lru_cache
from collections import defaultdict, Counter
from fractions import Fraction as F
import numpy as np
import math

@lru_cache(None)
def coord(n):
    return [sum(1<<x for x in range(1<<n) if (x>>i)&1) for i in range(n)]

def orbit(n,m):
    full=(1<<(1<<n))-1
    c=coord(n)
    low=full^c[0]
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

def rows(n,G,D):
    A=np.indices((D-1,)*n,dtype=np.int16).reshape(n,-1).T+1
    A=np.minimum(A,D-A)
    B=np.array([(D-a,a) for a in range(1,D)],dtype=np.int64)
    k=D//2
    R={}
    count=Counter()
    for m in G:
        S=supports(n,m)
        if not S or (1<<n)-1 in S: continue
        Q=np.array([(m>>x)&1 for x in range(1<<n)],dtype=np.int64).reshape((2,)*n,order='F')
        for i in range(n):
            Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
        q=Q.reshape(-1)
        den=D**(n-1)
        ix=np.flatnonzero((q%den==0)&(q>0)&(q<D*den))
        t=A[ix]
        d=[]
        for i in range(n):
            H=abs(np.take(Q,1,axis=i)-np.take(Q,0,axis=i))
            d.append(np.broadcast_to(np.expand_dims(H,i),Q.shape).reshape(-1)[ix])
        d=np.array(d).T
        sums=np.stack([(d*(t==b)).sum(axis=1) for b in range(1,k+1)],axis=1)
        out=np.minimum(q[ix]//den,D-q[ix]//den)
        shapes={}
        for z,r in enumerate(ix):
            j=int(out[z]); ty=tuple(map(int,t[z]))
            if ty not in shapes:
                pats={tuple(sum((s>>i)&1 for i,b in enumerate(ty) if b==a)
                            for a in range(1,k+1)) for s in S}
                shapes[ty]=tuple(sorted(u for u in pats if not any(
                    u!=v and all(a<=b for a,b in zip(u,v)) for v in pats)))
            row=(j,tuple(map(int,sums[z])),shapes[ty])
            if row not in R:
                R[row]=(m,tuple(int(a)+1 for a in np.unravel_index(r,Q.shape)))
            count[j]+=1
    return R,count

# For any positive type degree weights w, test the row on v_b=sqrt(b(4-b)w_b).
# Put x=w_1/w_2. On each envelope segment the squared rate is proportional
# to (a sqrt(3x)+2b)^2/(h*x+l); only intersections, stationary points and
# endpoints can maximize it. The comparison at every candidate is rational.
def quarter(j,s,H,den):
    a,b=s
    K=j*(4-j)*den**2
    X={F(0)}
    for h,l in H:
        if h*l*a*b:
            X.add(F(3*a*a*l*l,4*b*b*h*h))
        for g,v in H:
            if h!=g and (v-l)*(h-g)>0:
                X.add(F(v-l,h-g))
    inf=K*max(h for h,l in H)
    ok=3*a*a<=inf
    best=3*a*a/inf if inf else 0
    arg="infty"
    for x in X:
        rhs=K*max(h*x+l for h,l in H)
        gap=rhs-3*a*a*x-4*b*b
        ok &= gap>=0 and gap*gap>=48*a*a*b*b*x
        val=(a*math.sqrt(3*float(x))+2*b)**2/float(rhs) if rhs else 0
        if val>best:
            best=val; arg=str(x)
    return ok,best,arg

r4=reps(4,range(1<<16))
c4=[m for m in r4 if all(not c or i.bit_count()<=3 for i,c in enumerate(spec(4,m)))]
c5=extend(4,3,c4)
for n,G in [(3,reps(3,range(256))),(4,r4),(5,c5)]:
    G=[m for m in G if essential(n,m)]
    R,count=rows(n,G,4)
    bad=Counter(); worst={}; common={}
    for (j,s,H),ex in R.items():
        den=4**(n-1)
        ok,val,x=quarter(j,s,H,den)
        if not ok: bad[j]+=1
        if j not in worst or val>worst[j][0]:
            worst[j]=(val,x,hex(ex[0]),ex[1],s,H)
        score=(s[0]*math.sqrt(3)+2*s[1])**2/(j*(4-j)*den**2*max(map(sum,H)))
        if j not in common or score>common[j]:
            common[j]=score
    print("n",n,"essential classes",len(G),"qualifying assignments",dict(count),
          "distinct rows",len(R),"exact row failures",dict(bad))
    print("worst weight-dependent normalized squared rates",worst)
    print("worst common-degree normalized squared rates",common)
```
