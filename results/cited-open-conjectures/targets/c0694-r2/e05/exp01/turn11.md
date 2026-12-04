```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from hashlib import sha256
import numpy as np

@lru_cache(None)
def parts(n, cap=16):
    return ((),) if not n else tuple((a,)+q for a in range(min(n,cap),0,-1)
                                    for q in parts(n-a,a))

@lru_cache(None)
def chi(lam, mu):
    if not mu:
        return int(not lam)
    B = {(lam[i] if i<len(lam) else 0)+15-i for i in range(16)}
    ans = 0
    for b in B:
        a = b-mu[0]
        if a<0 or a in B:
            continue
        nb = sorted((B-{b})|{a}, reverse=True)
        nu = tuple(x for i,v in enumerate(nb) if (x:=v-15+i)>0)
        ans += (-1)**sum(a<v<b for v in B)*chi(nu,mu[1:])
    return ans

shapes = [(8,2,1,1,1,1,1,1),(7,3,2,1,1,1,1),(7,2,2,2,2,1),
          (6,4,2,2,1,1),(6,3,3,2,2),(5,5,2,2,2),(4,4,4,4)]
assert all(sum(a*(a-1)//2-i*a for i,a in enumerate(lam))==0 for lam in shapes)
pr = np.array([1,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53], np.int64)
def code(p):
    return prod(int(pr[i]) for i in p)
Z = np.zeros((65537,7),np.int32)
for p in parts(16):
    Z[code(p)] = [chi(l,p) for l in shapes]
I = tuple(range(16))
def perm(cs):
    g = list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]):
            g[i] = j
    return tuple(g)
def mul(g,h):
    return tuple(h[i] for i in g)
T = [perm([q]) for q in combinations(I,2)]
forb = {mul(t,u) for j,t in enumerate(T) for u in T[:j]}
def weak(n,k):
    if k==1:
        yield (n,)
    else:
        for a in range(n+1):
            for d in weak(n-a,k-1):
                yield (a,)+d
def vp(n,p):
    e=0
    while n%p==0:
        n//=p; e+=1
    return e

def congruences(A,b,mods,p,Q):
    # All rows are first embedded in Z/Q. Unit-pivot elimination followed
    # by division of the remaining equations by p works also for p powers.
    R = np.c_[A,b]*(Q//mods[:,None])%Q
    rec=[]; used=set(); h=0; q=Q
    while q>1 and h<len(R):
        for j in range(A.shape[1]):
            if j in used: continue
            nz=np.flatnonzero(R[h:,j]%p)
            if not len(nz): continue
            i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
            row=R[h]*pow(int(R[h,j]),-1,q)%q
            idx=np.flatnonzero(R[h+1:,j])+h+1
            if len(idx):
                R[idx]=(R[idx]-R[idx,j,None]*row)%q
            rec.append((j,row,q)); used.add(j); h+=1
            if h==len(R): break
        if h==len(R): break
        if np.any(R[h:,:-1]%p):
            continue
        if np.any(R[h:,-1]%p):
            return None
        R[h:]//=p; q//=p
    x=np.zeros(A.shape[1],np.int64)
    for j,row,q in reversed(rec):
        x[j]=(row[-1]-row[:-1]@x)%q
    assert np.all((A@x-b)%mods==0)
    return x

def run(lens):
    k=sum(lens); m=16-k
    B=[(d,p) for n in range(m+1) for d in weak(n,k) for p in parts(m-n)]
    di={b:i for i,b in enumerate(B)}
    S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
    K=[]
    for sh in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,sh):
            q=len(r); r.extend(q+(i+a)%l for i in range(l))
        K.append((r,[r.index(i) for i in range(k)]))
    sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
    dm=np.array([[di[(tuple(d[i] for i in u),p)] for d,p in B] for r,u in K],np.int32)
    rep=sm.min(0); ss=np.unique(rep)
    bpar=np.array([(m-len(p))%2 for d,p in B])
    def parity(s):
        return sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
    reps={s:np.flatnonzero((dm[sm[:,s]==s].min(0)==np.arange(len(B))) &
                            (bpar==parity(S[s]))) for s in ss}
    def key(g):
        gap=[]; nex=[]; seen=set(range(k))
        for i in range(k):
            j=g[i]; a=0
            while j>=k:
                seen.add(j); j=g[j]; a+=1
            gap.append(a); nex.append(j)
        p=[]
        for i in range(k,16):
            if i in seen: continue
            j=i; a=0
            while j not in seen:
                seen.add(j); j=g[j]; a+=1
            p.append(a)
        h=si[tuple(nex)]; b=di[(tuple(gap),tuple(sorted(p,reverse=True)))]
        return int(rep[h]),int(dm[sm[:,h]==rep[h],b].min())
    cs=[]; j=0
    for l in lens:
        cs.append(tuple(range(j,j+l))); j+=l
    c=perm(cs)
    prescribed={key(g):0 for g in forb|{mul(u,c) for u in forb}}
    prescribed.update({key(I):1,key(c):1})
    base=np.array([factorial(m)//prod(l**v*factorial(v) for l,v in Counter(p).items())
                   for d,p in B],np.int64)
    sk=[]; bk=[]; sz=[]; pk=[]
    for s in ss:
        h=reps[s]
        stab=(dm[sm[:,s]==s][:,h]==h).sum(0)
        sk.append(np.full(len(h),s,np.int32)); bk.append(h)
        sz.append(base[h]*len(K)//stab)
        pk.append(np.array([prescribed.get((int(s),int(b)),-1) for b in h],np.int8))
    sk=np.concatenate(sk); bk=np.concatenate(bk); sz=np.concatenate(sz); pk=np.concatenate(pk)
    assert sz.sum()==factorial(16)//2 and np.sum(pk>=0)==len(prescribed)
    def masks(s):
        seen=set(); out=[]
        for i in range(k):
            if i in seen: continue
            j=i; mask=0
            while j not in seen:
                seen.add(j); mask|=1<<j; j=s[j]
            out.append(mask)
        return tuple(sorted(out))
    cy=[masks(s) for s in S]; cp=sorted(set(cy)); ci={p:i for i,p in enumerate(cp)}
    wm=np.zeros((1<<k,len(B)),np.int32); ds=np.array([d for d,p in B]).T
    for u in range(1,1<<k):
        b=u&-u; wm[u]=wm[u^b]+ds[b.bit_length()-1]+1
    rest=np.array([code(p) for d,p in B],np.int64)
    X=np.empty((len(B),len(cp),7),np.int32)
    for j,q in enumerate(cp):
        v=rest.copy()
        for u in q: v*=pr[wm[u]]
        X[:,j,:]=Z[v]
    hs=sorted(range(len(S)),key=lambda h:rep[h])
    starts=np.flatnonzero(np.r_[True,np.diff(rep[hs])!=0])
    ih=[tuple(S[h].index(i) for i in range(k)) for h in hs]
    look={s:np.array([ci[cy[si[mul(S[s],u)]]] for u in ih]) for s in ss}
    @lru_cache(3500)
    def row(i):
        return np.add.reduceat(X[bk[i],look[sk[i]]],starts,axis=0).ravel()
    rng=np.random.default_rng(16+k)
    for p in (2,3,5):
        e=vp(120,p)
        v=np.zeros(len(sz),np.int16)
        n=sz.copy(); ok=n%p==0
        while ok.any():
            v[ok]+=1; n[ok]//=p; ok=n%p==0
        for a in (0,1,2):
            # x_F = |F|*(p^a + row(F) u)/(120 p^a).
            # Require p-integrality on EVERY orbit, plus the required residue
            # mod p on every prescribed orbit. These imply a full solution
            # modulo p of Mx=|D| because the trial satisfies it over Q.
            ex=e+a+(pk>=0).astype(np.int16)-v
            ids=np.flatnonzero(ex>0)
            mods=np.ones(len(sz),np.int64)
            mods[ids]=p**ex[ids].astype(np.int64)
            rhs=np.full(len(sz),-p**a,np.int64)
            assert np.all(sz[pk==1]==1)
            rhs[pk==1]+=120*p**a
            Q=p**(e+a+1)
            local=np.union1d(np.intersect1d(ids,np.flatnonzero(pk>=0)),
                             rng.choice(ids,min(180,len(ids)),replace=False))
            status="not settled"
            for step in range(7):
                A=np.array([row(int(i)) for i in local],np.int64)
                u=congruences(A,rhs[local],mods[local],p,Q)
                if u is None:
                    status="trial inconsistent"
                    break
                fails=[]
                for off in range(0,len(ids),320):
                    jj=ids[off:off+320]
                    M=np.array([row(int(i)) for i in jj],np.int64)
                    ff=jj[(M@u-rhs[jj])%mods[jj]!=0]
                    fails.extend(ff.tolist())
                    if len(fails)>=240: break
                if not fails:
                    status="full modular solution"
                    break
                local=np.union1d(local,rng.choice(fails,min(110,len(fails)),replace=False))
            print("branch",lens,"p",p,"coefficient denominator p^",a,
                  "nonautomatic congruences",len(ids),"solved rows",len(local),status,
                  "coefficient digest" if status=="full modular solution" else "",
                  sha256(u.astype("<i8").tobytes()).hexdigest()[:20] if status=="full modular solution" else "",
                  flush=True)
            if status=="full modular solution": break

for lens in [(5,), (4,2)]:
    run(lens)
```
