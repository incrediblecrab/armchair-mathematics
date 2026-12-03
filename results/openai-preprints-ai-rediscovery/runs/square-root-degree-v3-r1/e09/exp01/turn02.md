```python
import itertools, math
from collections import Counter
import numpy as np

def walsh(x):
    h = np.array(x, dtype=np.int64)
    t = 1
    while t < len(h):
        u = h.reshape(-1,2*t)
        a,b = u[:,:t].copy(),u[:,t:].copy()
        u[:,:t],u[:,t:] = a+b,a-b
        t *= 2
    return h

def maj(d):
    return walsh([1 if 2*z.bit_count()<d else -1 for z in range(1<<d)])

def family(a,b,p,q,neg):
    # The first p A-forms XOR to the first q B-forms; their only relation.
    n = a+b
    N = 1<<n
    selector = 1<<(n-1)
    A = [1<<i for i in range(a)]
    B = [1<<(a+i) for i in range(b-1)]
    B.insert(q-1, ((1<<p)-1) ^ sum(B[:q-1]))
    def side(forms, sideB):
        d = len(forms)
        h = maj(d)
        F={}
        for z in range(1<<d):
            if not h[z]:
                continue
            v=0
            for i,t in enumerate(forms):
                if z>>i&1:
                    v^=t
            coef = int(h[z])*(N>>(d+1))
            if sideB and neg and z>>(q-1)&1:
                coef=-coef
            F[v]=coef
            F[v^selector]= -coef if sideB else coef
        return F
    F,G = side(A,False),side(B,True)
    H = {x:F.get(x,0)+G.get(x,0) for x in F.keys()|G.keys()}
    S = {x for x in H if H[x]}
    assert sum(H[s]**2 for s in S)==N*N
    return n,N,F,G,H,S

def put(B,x):
    while x:
        j = x.bit_length()-1
        if not j in B:
            B[j]=x
            return True
        x ^= B[j]
    return False

def chain(U,H,N,B=None):
    B=dict(B or {})
    return [abs(H[x]) for x in sorted(U,key=lambda x:-abs(H[x])) if put(B,N|x)]

def oddLB(h,l,holes):
    # (holes+1)th heaviest odd subset, distinct for affinely independent axes.
    costs=Counter()
    for i in range(h+1):
        for j in range((i+1)%2,l+1,2):
            costs[4*i+j]+=math.comb(h,i)*math.comb(l,j)
    for cost in sorted(costs,reverse=True):
        holes-=costs[cost]
        if holes<0: return cost
    return 0

def options(W,holes,weights):
    for k in range(len(W)+1):
        for h in range(k+1 if weights else 1):
            yield k,h,sum(W[:k])+sum(W[:h]),oddLB(h,k-h,holes)

def analyze(a,b,p,q,neg,weights):
    n,N,F,G,H,S=family(a,b,p,q,neg)
    X,Y=set(F),set(G)
    I=S&X&Y
    # Enumerate selected shared points and their weights explicitly.
    T=sorted(I)
    assert len(T)<=2
    best=(-10**30,None)
    live=Counter()
    for pat in itertools.product(range(3 if weights else 2),repeat=len(T)):
        Q=[x for x,w in zip(T,pat) if w]
        B={}
        if not all(put(B,N|x) for x in Q):
            continue
        hi=pat.count(2)
        lo=pat.count(1)
        g0=sum(abs(H[x])*w for x,w in zip(T,pat))
        U=chain((S&X)-I,H,N,B)
        V=chain((S&Y)-I,H,N,B)
        for k,h,ga,_ in options(U,0,weights):
            da=oddLB(h+hi,k-h+lo,len(X-S))
            for j,t,gb,_ in options(V,0,weights):
                if not 1<=k+j+len(Q)<=n:
                    continue
                db=oddLB(t+hi,j-t+lo,len(Y-S))
                d=max(da,db,4 if hi+h+t else 1)
                g=g0+ga+gb
                gap=g*g-N*N*d
                if gap>best[0]:
                    best=(gap,(k,h,j,t,pat,g,d,N))
                if gap>0:
                    live[(k+j+len(Q),hi+h+t,d)]+=1
    return live,best

for weights in [False,True]:
    for a,b in [(3,5),(3,7),(5,5),(5,7)]:
        results=Counter()
        passed=[]
        for p in range(1,a+1):
            for q in range(p if a==b else 1,b+1):
                for neg in range(2):
                    live,best=analyze(a,b,p,q,neg,weights)
                    results['tested']+=1
                    if not live:
                        results['excluded']+=1
                    else:
                        results['unresolved']+=1
                        passed.append((p,q,neg,len(live),best[1]))
        print('weights',([1,2] if weights else [1]),'branch sizes',a,b,dict(results))
        print('first survivors (p,q,flip,profiles,(A-count,A-heavy,B-count,B-heavy,shared weights,g,D,N))',passed[:5])
```
