```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import factorial, prod, gcd
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def parts(n,m=16):
    return ((),) if not n else tuple((a,)+q for a in range(min(n,m),0,-1) for q in parts(n-a,a))

@lru_cache(None)
def chi(lam,mu):
    if not mu: return int(not lam)
    B={(lam[i] if i<len(lam) else 0)+15-i for i in range(16)}
    ans=0
    for b in B:
        a=b-mu[0]
        if a<0 or a in B: continue
        nb=sorted((B-{b})|{a},reverse=True)
        nu=tuple(x for i,v in enumerate(nb) if (x:=v-15+i)>0)
        ans+=(-1)**sum(a<v<b for v in B)*chi(nu,mu[1:])
    return ans

shapes=[(8,2,1,1,1,1,1,1),(7,3,2,1,1,1,1),(7,2,2,2,2,1),
        (6,4,2,2,1,1),(6,3,3,2,2),(5,5,2,2,2),(4,4,4,4)]
assert all(sum(a*(a-1)//2-i*a for i,a in enumerate(l))==0 for l in shapes)
pr=np.array([1,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53],np.int64)
Z=np.zeros((65537,7),np.int32)
for q in parts(16):
    Z[prod(int(pr[i]) for i in q)]=[chi(l,q) for l in shapes]
I=tuple(range(16))
def mul(g,h): return tuple(h[i] for i in g)
def perm(cs):
    g=list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]): g[i]=j
    return tuple(g)
T=[perm([q]) for q in combinations(I,2)]
forb={mul(t,u) for j,t in enumerate(T) for u in T[:j]}
def weak(n,k):
    if k==1: yield (n,)
    else:
        for a in range(n+1):
            for d in weak(n-a,k-1): yield (a,)+d
def vp(n,p):
    assert n
    e=0
    while n%p==0: n//=p; e+=1
    return e
def piv(A,p=1000003):
    R=A%p; h=0; cols=[]
    for j in range(R.shape[1]):
        nz=np.flatnonzero(R[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
        row=R[h]*pow(int(R[h,j]),-1,p)%p
        R[h+1:]=(R[h+1:]-R[h+1:,j:j+1]*row)%p
        cols.append(j); h+=1
        if h==len(R): break
    return cols

def echelon(R,p,q,stop=1):
    R=R.copy()%q
    h=0; rec=[]; used=set()
    while h<len(R) and q>=stop and q>1:
        for j in range(R.shape[1]-1):
            if j in used: continue
            nz=np.flatnonzero(R[h:,j]%p)
            if not len(nz): continue
            i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
            row=R[h]*pow(int(R[h,j]),-1,q)%q
            idx=np.flatnonzero(R[h+1:,j])+h+1
            if len(idx): R[idx]=(R[idx]-R[idx,j,None]*row)%q
            rec.append((j,row,q)); used.add(j); h+=1
            if h==len(R): break
        if h==len(R): break
        assert np.all(R[h:,:-1]%p==0)
        if np.any(R[h:,-1]%p): return None
        R[h:]//=p; q//=p
    return rec

def cong(A,b,mods,p,Q):
    rec=echelon(np.c_[A,b]*(Q//mods[:,None]),p,Q)
    if rec is None: return None
    u=np.zeros(A.shape[1],np.int64)
    for j,row,q in reversed(rec):
        u[j]=(row[-1]-row[:-1]@u)%q
    assert np.all((A@u-b)%mods==0)
    return u

def run(lens):
    k=sum(lens); m=16-k
    B=[(d,q) for n in range(m+1) for d in weak(n,k) for q in parts(m-n)]
    di={b:i for i,b in enumerate(B)}
    S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
    K=[]
    for sh in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,sh):
            q=len(r); r.extend(q+(i+a)%l for i in range(l))
        K.append((r,[r.index(i) for i in range(k)]))
    sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
    dm=np.array([[di[(tuple(d[i] for i in u),q)] for d,q in B] for r,u in K],np.int32)
    rep=sm.min(0); ss=np.unique(rep)
    bpar=np.array([(m-len(q))%2 for d,q in B])
    def parity(s): return sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
    reps={s:np.flatnonzero((dm[sm[:,s]==s].min(0)==np.arange(len(B))) &
                            (bpar==parity(S[s]))) for s in ss}
    def key(g):
        gap=[]; nex=[]; seen=set(range(k))
        for i in range(k):
            j=g[i]; a=0
            while j>=k: seen.add(j); j=g[j]; a+=1
            gap.append(a); nex.append(j)
        rest=[]
        for i in range(k,16):
            if i in seen: continue
            j=i; a=0
            while j not in seen: seen.add(j); j=g[j]; a+=1
            rest.append(a)
        h=si[tuple(nex)]; b=di[(tuple(gap),tuple(sorted(rest,reverse=True)))]
        return int(rep[h]),int(dm[sm[:,h]==rep[h],b].min())
    cs=[]; j=0
    for l in lens:
        cs.append(tuple(range(j,j+l))); j+=l
    c=perm(cs)
    prescribed={key(g):-1 for g in forb|{mul(u,c) for u in forb}}
    prescribed.update({key(I):119,key(c):119})
    base=np.array([factorial(m)//prod(l**v*factorial(v) for l,v in Counter(q).items())
                   for d,q in B],np.int64)
    sk=[]; bk=[]; sz=[]; pk=[]
    for s in ss:
        h=reps[s]
        stab=(dm[sm[:,s]==s][:,h]==h).sum(0)
        sk.append(np.full(len(h),s,np.int32)); bk.append(h)
        sz.append(base[h]*len(K)//stab)
        pk.append(np.array([prescribed.get((int(s),int(b)),-2) for b in h],np.int16))
    sk=np.concatenate(sk); bk=np.concatenate(bk); sz=np.concatenate(sz); pk=np.concatenate(pk)
    assert sz.sum()==factorial(16)//2 and np.sum(pk!=-2)==len(prescribed)
    def masks(s):
        seen=set(); out=[]
        for i in range(k):
            if i in seen: continue
            j=i; mask=0
            while j not in seen: seen.add(j); mask|=1<<j; j=s[j]
            out.append(mask)
        return tuple(sorted(out))
    cy=[masks(s) for s in S]; cp=sorted(set(cy)); ci={q:i for i,q in enumerate(cp)}
    wm=np.zeros((1<<k,len(B)),np.int32); ds=np.array([d for d,q in B]).T
    for u in range(1,1<<k):
        b=u&-u; wm[u]=wm[u^b]+ds[b.bit_length()-1]+1
    rest=np.array([prod(int(pr[i]) for i in q) for d,q in B],np.int64)
    X=np.empty((len(B),len(cp),7),np.int32)
    for j,q in enumerate(cp):
        v=rest.copy()
        for u in q: v*=pr[wm[u]]
        X[:,j,:]=Z[v]
    hs=sorted(range(len(S)),key=lambda h:rep[h])
    starts=np.flatnonzero(np.r_[True,np.diff(rep[hs])!=0])
    ih=[tuple(S[h].index(i) for i in range(k)) for h in hs]
    look={s:np.array([ci[cy[si[mul(S[s],u)]]] for u in ih]) for s in ss}
    @lru_cache(1400)
    def row(i):
        return np.add.reduceat(X[bk[i],look[sk[i]]],starts,axis=0).ravel()
    ids0=np.flatnonzero(pk!=-2)
    A=np.array([row(int(i)) for i in ids0],np.int64)
    b=pk[ids0].astype(np.int64)
    rr=piv(A.T); a=A[rr]; target=b[rr]
    dmz=lambda x:DomainMatrix.from_list(x.tolist(),ZZ)
    # From the seven exact square-minor pin solutions of turn 12.
    base_den=120*(6930 if k==5 else 3780)
    rng=np.random.default_rng(81400+k)
    opts=([(2,1,6),(3,2,3),(5,0,2),(7,1,1),(11,1,1)] if k==5 else
          [(2,2,7),(3,1,3),(5,0,1),(7,1,1)])
    for p,first,maxpin in opts:
        val=np.zeros(len(sz),np.int16); n=sz.copy(); ok=n%p==0
        while ok.any():
            val[ok]+=1; n[ok]//=p; ok=n%p==0
        for e in range(first,first+3):
            D=p**e; Q=p**(vp(120,p)+e)
            # Normalize all pin rows p-adically before reducing them modulo Q.
            # Then an exact correction on the pivot minor can preserve u mod Q.
            large=Q*p**(maxpin+1)
            assert large**2<2**62
            rec=echelon(np.c_[a,D*target],p,large,stop=Q)
            if rec is None or len(rec)!=len(rr):
                print(lens,p,e,"pin normalization failed",flush=True); continue
            ix=[j for j,r,n in rec]
            P=np.array([r%Q for j,r,n in rec])
            ex=vp(Q,p)-val
            ids=np.flatnonzero(ex>0)
            mods=np.ones(len(sz),np.int64); mods[ids]=p**ex[ids].astype(np.int64)
            local=rng.choice(ids,min(180,len(ids)),replace=False)
            status="not settled"
            for step in range(12):
                V=np.array([row(int(i)) for i in local],np.int64)
                u=cong(np.vstack([P[:,:-1],V]),np.r_[P[:,-1],np.full(len(V),-D)],
                       np.r_[np.full(len(P),Q),mods[local]],p,Q)
                if u is None:
                    status="restricted trial inconsistent"; break
                fails=[]
                for off in range(0,len(ids),320):
                    jj=ids[off:off+320]
                    M=np.array([row(int(i)) for i in jj],np.int64)
                    fails.extend(jj[(M@u+D)%mods[jj]!=0].tolist())
                    if len(fails)>=240: break
                if not fails:
                    status="all orbit congruences pass"; break
                local=np.union1d(local,rng.choice(fails,min(110,len(fails)),replace=False))
            print(lens,p,"D",D,"Q",Q,"nonautomatic",len(ids),"local",len(local),status,flush=True)
            if status!="all orbit congruences pass": continue
            y,den=dmz(a[:,ix]).solve_den(dmz((D*target-a@u)[:,None]),method="rref")
            yn=np.array([int(t[0]) for t in y.to_list()],object); den=int(den)
            g=reduce(gcd,(int(t) for t in yn),abs(den))
            den//=g; yn=yn//g
            assert den%p and all(v%Q==0 for v in yn)
            vec=u.astype(object)*den
            vec[ix]+=yn
            assert np.all(A.astype(object)@vec==b.astype(object)*D*den)
            # All counts |F|(D*den+row(F)*vec)/(120*D*den) are p-integral.
            raw=120*D*abs(den)
            denominator_bound=raw//p**vp(raw,p)
            base_den=gcd(base_den,denominator_bound)
            print(lens,p,"EXACT p-integral solution with both pins exact;",
                  "correction denominator bits",abs(den).bit_length(),
                  "simultaneous count denominator gcd",base_den,flush=True)
            break
    print(lens,"final common count denominator by integer Bezout combination",base_den,
          "(no box bounds in this test)",flush=True)

for ls in [(5,), (4,2)]: run(ls)
```
