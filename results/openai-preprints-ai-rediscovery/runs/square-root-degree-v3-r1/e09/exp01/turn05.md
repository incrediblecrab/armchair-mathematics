```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from collections import Counter
import math
import numpy as np
from scipy.optimize import minimize

def put(B,x):
    while x:
        j=x.bit_length()-1
        if j not in B:
            B[j]=x
            return True
        x ^= B[j]
    return False

@lru_cache(None)
def maj(d,u):
    return sum((1 if 2*y.bit_count()<d else -1)*(-1)**((u&y).bit_count()%2)
               for y in range(1<<d))

def family(a,b,p,q,flip):
    n=a+b
    N=1<<n
    selector=N//2
    A=[1<<i for i in range(a)]
    B=[1<<(a+i) for i in range(b-1)]
    B.insert(q-1,((1<<p)-1)^sum(B[:q-1]))
    def side(forms,second):
        out={}
        d=len(forms)
        for u in range(1<<d):
            w=maj(d,u)*(N>>(d+1))
            if not w: continue
            x=N
            for i,v in enumerate(forms):
                if u>>i&1: x ^= v
            if second and flip and u>>(q-1)&1: w=-w
            out[x]=w
            out[x^selector]= -w if second else w
        return out
    F,G=side(A,False),side(B,True)
    H={x:F.get(x,0)+G.get(x,0) for x in F.keys()|G.keys()}
    assert sum(t*t for t in H.values())==N*N
    return n,N,selector,F,G,H

def greedy(side,exclusive,init):
    B=dict(init)
    return [abs(side[x]) for x in sorted(exclusive,key=lambda x:-abs(side[x]))
            if put(B,x)]

def inclusion(m,hole_size):
    if m==0: return Q(1)
    if m%2:
        return Q(m-2,m) if hole_size==m else Q(1)
    return Q(m-2,m-1) if hole_size==m-1 else Q(m-1,m)

def safe(e,f):
    return e+f<=1 and (1-e-f)**2>=4*e*f

@lru_cache(None)
def certificate(N,nums,words):
    # Return true only after checking an integer distribution on forced images.
    k=len(nums)
    P=np.array([[(w>>i)&1 for i in range(k)] for w in words],dtype=np.int64)
    def exact(cnt):
        T=sum(map(int,cnt))
        if T==0: return False
        marg=list(map(int,cnt@P))
        if min(marg)<=0: return False
        den=math.lcm(*marg)
        return T*sum(a*a*(den//m) for a,m in zip(nums,marg))<=N*N*den
    a2=(np.array(nums,dtype=float)/N)**2
    cnt=np.ones(len(words),dtype=np.int64)
    marg=cnt@P
    for it in range(600):
        if it%8==0 and cnt.sum()*sum(a2/marg)<1+1e-11 and exact(cnt):
            return True
        v=int(np.argmax(P@(a2/marg**2)))
        cnt[v]+=1
        marg+=P[v]
    def objective(x):
        q=np.maximum(x@P,1e-15)
        return np.sum(a2/q), -(P@(a2/q**2))
    ans=minimize(objective,cnt/cnt.sum(),jac=True,method='SLSQP',
                 bounds=[(0,1)]*len(words),
                 constraints=[dict(type='eq',fun=lambda x:x.sum()-1,
                                   jac=lambda x:np.ones_like(x))],
                 options={'ftol':1e-13,'maxiter':160})
    if np.isfinite(ans.x).all():
        for den in (8,12,16,24,32,48,64,120,1000,1000000,100000000):
            c=np.rint(np.clip(ans.x,0,1)*den).astype(np.int64)
            if exact(c): return True
    return False

def subsets(v):
    u=v
    while u:
        yield u
        u=(u-1)&v
    yield 0

def analyze(a,b,p,q,flip):
    n,N,sel,F,G,H=family(a,b,p,q,flip)
    X,Y=set(F),set(G)
    I=sorted(x for x in X&Y if H[x])
    holes={x for x in H if not H[x]}
    assert len(holes)<=1
    if holes:
        assert len(I)==1 and I[0]^sel in holes
    counts=Counter()
    bad=[]
    for s in range(len(I)+1):
        for shared in combinations(I,s):
            init={}
            if not all(put(init,x) for x in shared): continue
            U=greedy(F,X-Y,init)
            V=greedy(G,Y-X,init)
            se=[sum((Q(abs(side[x]*H[x]),abs(F[x])+abs(G[x])))**2
                    for x in shared) for side in (F,G)]
            for i in range(len(U)+1):
                for j in range(len(V)+1):
                    k=s+i+j
                    if not 1<=k<=n: continue
                    m,l=s+i,s+j
                    ua=(se[0]+sum(w*w for w in U[:i]))/Q(N*N)
                    vb=(se[1]+sum(w*w for w in V[:j]))/Q(N*N)
                    # Only a single hole exists; its image cannot remove a
                    # selected singleton. Odd subsets on opposite sides have
                    # no common nonsingleton here when a hole exists.
                    flags=[(0,0)]
                    if holes and m>=3: flags.append((m if m%2 else m-1,0))
                    if holes and l>=3: flags.append((0,l if l%2 else l-1))
                    if all(safe(ua/inclusion(m,ha),vb/inclusion(l,hb)) for ha,hb in flags):
                        counts['separate-flat bound']+=1
                        continue
                    A=(1<<m)-1
                    B=((1<<s)-1)|(((1<<j)-1)<<m)
                    OA={u for u in subsets(A) if u.bit_count()%2}
                    OB={u for u in subsets(B) if u.bit_count()%2}
                    fullA=(m==a+1)
                    fullB=(l==b+1)
                    # The homogeneous selector direction is in both branch
                    # spans. A fully spanned side expresses it as a nonempty
                    # even subset of its axes. Its image is therefore known
                    # up to this finite list, with no free outside bits.
                    fixed=fullA or fullB
                    ambient=A&B if fullA and fullB else A if fullA else B
                    deltas=([u for u in subsets(ambient) if u and not u.bit_count()%2]
                            if fixed else [0])
                    nums=tuple(abs(H[x]) for x in shared)+tuple(U[:i])+tuple(V[:j])
                    groups=tuple([0]*s+[1]*i+[2]*j)
                    seen=set()
                    for d in deltas:
                        W=OA|OB|{u^d for u in OA|OB}
                        if not holes:
                            missing=[-1]
                        elif fixed and s:
                            missing=[1^d]
                        elif fixed:
                            missing=sorted(OA if fullA else OB)
                        else:
                            missing=[-1]+sorted(W)
                        for h in missing:
                            # Every selected singleton really is supported,
                            # regardless of collisions under the projection.
                            if h>=0 and h.bit_count()==1: h=-1
                            key=tuple(sorted((groups[t],nums[t],(d>>t)&1,
                                              ((h>>t)&1) if h>=0 else 0)
                                             for t in range(k)))
                            if key in seen: continue
                            seen.add(key)
                            ha=h.bit_count() if h in OA else 0
                            hb=h.bit_count() if h in OB else 0
                            if safe(ua/inclusion(m,ha),vb/inclusion(l,hb)):
                                counts['located-hole bound']+=1
                                continue
                            W1=W-{h}
                            maximal=tuple(sorted(u for u in W1
                                                 if not any(u!=v and (u&v)==u for v in W1)))
                            if certificate(N,nums,maximal):
                                counts['joint rational certificate']+=1
                            else:
                                counts['unresolved geometry']+=1
                                bad.append((s,i,j,nums,d,h,maximal))
    return counts,bad

total=Counter()
survivors=[]
for p in range(1,4):
    for q in range(1,6):
        for flip in range(2):
            c,bad=analyze(3,5,p,q,flip)
            total.update(c)
            total['tables']+=1
            if not bad: total['all real weights excluded']+=1
            else: survivors.append(((p,q,flip),len(bad),bad[0]))
print(dict(total))
print('first unresolved cases:',survivors[:4])
print('distinct numerical searches (success requires exact rational check):',certificate.cache_info())
```
