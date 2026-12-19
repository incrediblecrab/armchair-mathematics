```python
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial, lcm
from time import monotonic
import hashlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog

names = r"""G@n^Vk GK]}vK H?LT^nx H?Mm^jz H@Q}~Zr H@UmfZ} H@Un^f{ H@Y]~Zr H@jVVn{ HBfevN{ HBh[~Zr HM^vE]k HM^vE]m HM^vE^Q HMl^fRk HMlm^P\ HMlnfP\ HMl}^PX HMl~eNO HMl~fRF HMnvUNg H[^e|pW""".split()

@lru_cache(None)
def chains(n):
    p=np.fromiter((i for t in permutations(range(n)) for i in t),
                  dtype=np.uint16,count=n*factorial(n)).reshape(-1,n)
    return np.bitwise_or.accumulate(np.left_shift(np.uint16(1),p),axis=1)

def run(code,deadline):
    graph=nx.from_graph6_bytes(code.encode()); n=len(graph); V=range(n)
    A=nx.to_numpy_array(graph,nodelist=V,dtype=np.int64)
    R=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    size=R.sum(1); E=np.eye(n,dtype=np.int64); O=np.ones(n,dtype=np.int64)
    II,JJ=np.triu_indices(n)
    rows=[]; seen=set()
    def add(K):
        div=np.gcd.reduce(abs(K).ravel())
        if not div:return
        K=K//div
        key=K.tobytes()
        if key not in seen:
            rows.append(K); seen.add(key)
    # Negative row contradicts a strict stationary crossing; all these
    # rows in fact have to be strictly positive there.
    for i in V:
        U=np.outer(O-E[i],A[i])
        add(9*(U+U.T)-8)
    ind=[s for s,z in enumerate(R) if not z@A@z]
    two={s|t for s in ind for t in ind}; three={s|t for s in two for t in ind}
    for s in sorted(three):
        if all((s|1<<i) not in three for i in V if not s>>i&1):
            add(6*A+3*A*(1-np.outer(R[s],R[s]))-4)
    for tri in nx.enumerate_all_cliques(graph):
        if len(tri)!=3:continue
        B=A[:,tri]
        # Centered neighborhood vector on this triangle. C=Z Z'/9
        # agrees with the exact negative part on the balanced triangle.
        Z=3*B-B.sum(1)[:,None]
        add(9*(9*A+Z@Z.T)**2-4*81)
    def gram(w):
        r=np.sqrt(w)
        d,U=np.linalg.eigh((r[:,None]*A)*r)
        Z=np.rint(48*U*np.sqrt(np.maximum(0,-d))/r[:,None]).astype(np.int64)
        M=48**2*A+Z@Z.T
        assert int(abs(M).max())<2**23
        add(9*M*M-4*48**4)
    gram(O)
    for s in range(1,(1<<n)-1):
        if 2<size[s]<n-1:
            gram(O+16*R[s])
    bank=np.array(rows)
    # Reuse an exact separating combination on all cones it certifies.
    # An order cone has prefix-indicator rays; a nonpositive polarized
    # matrix on those rays bounds every positive linear combination.
    active=chains(n)
    digest=hashlib.sha256()
    def sieve(K):
        nonlocal active
        T=R@K@R.T
        bad=T>0
        if bad[-1,-1]:return 0
        old=len(active)
        parts=[]
        for i in range(0,old,12000):
            P=active[i:i+12000]
            f=np.zeros(len(P),dtype=bool)
            for k in range(n):
                for j in range(k,n):
                    f |= bad[P[:,k],P[:,j]]
            parts.append(P[f])
        if parts: active=np.vstack(parts)
        if old!=len(active):
            digest.update(repr((K.tolist(),old-len(active))).encode())
        return old-len(active)

    # Select inexpensive, widely useful individual certificates first.
    rng=np.random.default_rng(81459+n)
    sample=active[rng.integers(len(active),size=384)]
    flags=[]
    for k,K in enumerate(bank):
        if K.sum()>0:continue
        z=R[sample]
        b=np.max((z@K)@z.transpose(0,2,1),axis=(1,2))<=0
        if b.any():flags.append((int(b.sum()),k))
    for _,k in sorted(flags,reverse=True)[:110]:
        if not len(active):break
        sieve(bank[k])
    elementary=len(active)
    certs=miss=0
    postponed=[]
    while len(active) and monotonic()<deadline:
        j=int(rng.integers(len(active)))
        P=R[active[j]]
        z=(P@bank)@P.T
        raw=z[:,II,JJ]
        # Nonnegative multipliers on the necessary quadratic inequalities.
        # Positive row/column scaling changes only the LP conditioning.
        scale=np.maximum(1,abs(raw).max(1))
        norm=raw/scale[:,None]/(P.sum(1)[II]*P.sum(1)[JJ])
        sel=np.argsort(np.max(norm,axis=1))[:90]
        def lp(sel):
            Z=norm[sel]
            return linprog(np.r_[np.zeros(len(sel)),1.],
                 A_ub=np.column_stack((Z.T,-np.ones(Z.shape[1]))),
                 b_ub=np.zeros(Z.shape[1]),A_eq=[np.r_[np.ones(len(sel)),0.]],
                 b_eq=[1],bounds=[(0,None)]*len(sel)+[(None,None)],method="highs")
        sol=lp(sel)
        if not sol.success or sol.x[-1]>-1e-8:
            sel=np.arange(len(bank));sol=lp(sel)
        found=False
        if sol.success and sol.x[-1]<=1e-10:
            inds=np.flatnonzero(sol.x[:-1]>1e-13)
            for limit in (1000,1000000,10000000000):
                # Exact integer matrix from positive rational row weights,
                # safely rescaled before its use in int64 ray arithmetic.
                co=[(int(sel[i]),max(0,round(float(sol.x[i])*limit*10**7/int(scale[sel[i]]))))
                    for i in inds]
                if not any(t for _,t in co):continue
                K=sum(t*bank[k].astype(object) for k,t in co)
                from math import gcd
                from functools import reduce
                div=reduce(gcd,(abs(int(t)) for t in K.flat),0)
                if not div:continue
                K=K//div
                if max(abs(int(t)) for t in K.flat)*n*n>=2**62:
                    continue
                K=K.astype(np.int64)
                if np.max(P@K@P.T)<=0:
                    assert sieve(K)>0
                    certs+=1;found=True;break
        if not found:
            postponed.append(tuple(map(int,active[j])))
            active[j]=active[-1] if active is not chains(n) else active[j]
            if active is chains(n):
                active=np.delete(active,j,axis=0)
            else:
                active=active[:-1]
            miss+=1
            if miss>=60:break
    return (factorial(n),elementary,certs,len(active)+miss,miss,
            postponed[:1],digest.hexdigest()[:16])

start=monotonic(); left=[]
for i,s in enumerate(names):
    budget=min(24.,(270-(monotonic()-start))/(len(names)-i))
    if budget<=0: left.extend(names[i:]);break
    ans=run(s,monotonic()+budget)
    if ans[3]:left.append(s)
    print(s,"cones, after elementary, combinations, unclosed, LP misses, example, digest",
          ans,flush=True)
print("remaining",left)
```
