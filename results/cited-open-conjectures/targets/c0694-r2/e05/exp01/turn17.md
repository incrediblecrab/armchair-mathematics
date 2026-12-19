```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import permutations, product, combinations
from math import factorial, prod, gcd, lcm
import numpy as np
from sympy import ZZ, factorint
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def parts(n, m=16):
    return ((),) if not n else tuple((a,)+q for a in range(min(n,m),0,-1) for q in parts(n-a,a))

@lru_cache(None)
def chi(lam, mu):
    if not mu: return int(not lam)
    B = {(lam[i] if i<len(lam) else 0)+15-i for i in range(16)}
    ans = 0
    for b in B:
        a = b-mu[0]
        if a<0 or a in B: continue
        nb = sorted((B-{b})|{a}, reverse=True)
        nu = tuple(x for i,v in enumerate(nb) if (x:=v-15+i)>0)
        ans += (-1)**sum(a<v<b for v in B)*chi(nu, mu[1:])
    return ans

shapes=[(8,2,1,1,1,1,1,1),(7,3,2,1,1,1,1),(7,2,2,2,2,1),
        (6,4,2,2,1,1),(6,3,3,2,2),(5,5,2,2,2),(4,4,4,4)]
I=tuple(range(16))
def mul(g,h): return tuple(h[i] for i in g)
def perm(cs):
    g=list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]): g[i]=j
    return tuple(g)
def typ(g):
    unseen=set(range(len(g))); ls=[]
    while unseen:
        j=next(iter(unseen)); n=0
        while j in unseen: unseen.remove(j); j=g[j]; n+=1
        ls.append(n)
    return tuple(sorted(ls,reverse=True))
T=[perm([q]) for q in combinations(I,2)]
forb={mul(t,u) for j,t in enumerate(T) for u in T[:j]}
pr=np.array([1,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53],np.int64)
def code(q): return prod(int(pr[i]) for i in q)
Z=np.zeros((65537,7),np.int32)
for q in parts(16): Z[code(q)]=[chi(l,q) for l in shapes]
# Check the harmonicity used for every translated feature directly against the 120 swaps.
for q in parts(16):
    cs=[]; j=0
    for l in q: cs.append(tuple(range(j,j+l))); j+=l
    g=perm(cs)
    assert not np.any(sum((Z[code(typ(mul(t,g)))] for t in T),np.zeros(7,np.int64)))
print("direct transposition checks:",len(parts(16)),"cycle types x",len(shapes),"features, all zero",flush=True)

def weak(n,k):
    if k==1: yield (n,)
    else:
        for a in range(n+1):
            for d in weak(n-a,k-1): yield (a,)+d
def piv(A,p=1000003):
    R=A%p; h=0; cols=[]
    for j in range(R.shape[1]):
        nz=np.flatnonzero(R[h:,j]%p)
        if not len(nz): continue
        i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
        row=R[h]*pow(int(R[h,j]),-1,p)%p
        R[h+1:]=(R[h+1:]-R[h+1:,j:j+1]*row)%p
        cols.append(j); h+=1
        if h==len(R): break
    return cols
def echelon(R,p,q):
    R=R.copy()%q; h=0; rec=[]; used=set()
    while h<len(R) and q>1:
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
def dm(A): return DomainMatrix.from_list(A.tolist(),ZZ)
def exact(A,b):
    y,d=dm(A).solve_den(dm(b[:,None]),method="rref")
    yn=np.array([int(t[0]) for t in y.to_list()],object); d=int(d)
    f=reduce(gcd,(int(v) for v in yn),abs(d))
    if d<0: f=-f
    return yn//f,d//f

def run(lens):
    k=sum(lens); m=16-k
    B=[(d,q) for n in range(m+1) for d in weak(n,k) for q in parts(m-n)]
    di={b:i for i,b in enumerate(B)}
    S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
    K=[]
    for sh in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,sh):
            j=len(r); r.extend(j+(i+a)%l for i in range(l))
        K.append((r,[r.index(i) for i in range(k)]))
    sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
    dmapping=np.array([[di[(tuple(d[i] for i in u),q)] for d,q in B] for r,u in K],np.int32)
    rep=sm.min(0); ss=np.unique(rep)
    bpar=np.array([(m-len(q))%2 for d,q in B])
    def parity(s): return sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
    reps={s:np.flatnonzero((dmapping[sm[:,s]==s].min(0)==np.arange(len(B))) &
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
        return int(rep[h]),int(dmapping[sm[:,h]==rep[h],b].min())
    base=np.array([factorial(m)//prod(l**v*factorial(v) for l,v in Counter(q).items())
                   for d,q in B],np.int64)
    size={s:base[h]*len(K)//(dmapping[sm[:,s]==s][:,h]==h).sum(0) for s,h in reps.items()}
    small={(int(s),int(b)):int(v) for s,h in reps.items() for b,v in zip(h,size[s]) if v<=60}
    cs=[]; j=0
    for l in lens: cs.append(tuple(range(j,j+l))); j+=l
    c=perm(cs)
    pin={key(g):Fraction(-1) for g in forb|{mul(u,c) for u in forb}}
    pin.update({key(I):Fraction(119),key(c):Fraction(119)})
    for q in small: pin.setdefault(q,Fraction(-1))
    # Impose exactly the same nonzero small orbit counts as the bounded witness of turn 16.
    extra=[]
    if k==5:
        for s,t in [((0,3,4,2,1),3),((0,4,1,2,3),1),((1,0,4,2,3),2),((1,3,4,0,2),4)]:
            for i in (0,t):
                d=tuple(int(j==i) for j in range(k))
                extra.append((si[s],di[d,(1,)*(m-1)]))
    else:
        for s in [(2,3,0,1,5,4),(3,0,1,2,4,5)]:
            extra.append((si[s],di[(0,)*k,(2,)+(1,)*(m-2)]))
    for q in extra: pin[q]=Fraction(120,small[q])-1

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
    rest=np.array([code(q) for d,q in B],np.int64)
    X=np.empty((len(B),len(cp),7),np.int32)
    for j,q in enumerate(cp):
        v=rest.copy()
        for u in q: v*=pr[wm[u]]
        X[:,j,:]=Z[v]
    hs=sorted(range(len(S)),key=lambda h:rep[h])
    starts=np.flatnonzero(np.r_[True,np.diff(rep[hs])!=0])
    gi=np.repeat(np.arange(len(starts)),np.diff(np.r_[starts,len(hs)]))
    ih=[tuple(S[h].index(i) for i in range(k)) for h in hs]
    look={s:np.array([ci[cy[si[mul(S[s],u)]]] for u in ih]) for s in ss}
    @lru_cache(1400)
    def row(s,b):
        return np.add.reduceat(X[b,look[s]],starts,axis=0).ravel()
    keys=sorted(pin); D0=lcm(*(t.denominator for t in pin.values()))
    A=np.array([row(*q) for q in keys],np.int64)
    b=np.array([int(D0*pin[q]) for q in keys],np.int64)
    rr=piv(A.T); a=A[rr]; tar=b[rr]
    rng=np.random.default_rng(814817+k)
    g=0
    for it in range(6):
        order=np.arange(A.shape[1]) if not it else rng.permutation(A.shape[1])
        ix=order[piv(a[:,order])]
        y,d=exact(a[:,ix],tar)
        assert np.all(A[:,ix].astype(object)@y==b.astype(object)*d)
        g=gcd(g,d)
    bound=120*D0*g
    print(lens,"small counts fixed",len(small),"augmented pin rank",len(rr),
          "starting count denominator bound",bound,flush=True)
    fac=factorint(bound)
    for p0 in fac:
        p=int(p0)
        if bound%p: continue
        for e in range(6):
            D=D0*p**e; t=p**e*tar
            Q=1; v=120*D
            while v%p==0: v//=p; Q*=p
            huge=Q
            while huge*p<100000000: huge*=p
            rec=echelon(np.c_[a,t],p,huge)
            if rec is None or len(rec)!=len(rr) or any(q<Q for j,r,q in rec): continue
            ix=[j for j,r,q in rec]
            P=np.array([r%Q for j,r,q in rec],np.int64)
            cases={}
            for s,h in reps.items():
                mods=Q//np.gcd(Q,size[s])
                take=mods>1
                if take.any(): cases[int(s)]=(h[take],mods[take])
            pool=[(s,int(bi),int(mod)) for s,(h,mods) in cases.items() for bi,mod in zip(h,mods)]
            local=[pool[i] for i in rng.choice(len(pool),min(160,len(pool)),replace=False)] if pool else []
            ok=False
            for it in range(10):
                R=np.array([np.r_[row(s,bi),-D]*(Q//mod) for s,bi,mod in local],dtype=np.int64)
                rec2=echelon(np.vstack([P,R]) if len(R) else P,p,Q)
                if rec2 is None: break
                u=np.zeros(a.shape[1],np.int64)
                for j,r,q in reversed(rec2): u[j]=(r[-1]-r[:-1]@u)%q
                bad=[]
                for s,(h,mods) in cases.items():
                    ca=np.zeros((len(cp),7),np.int64)
                    np.add.at(ca,look[s],u.reshape(-1,7)[gi])
                    for j in range(0,len(h),600):
                        hh=h[j:j+600]; mm=mods[j:j+600]
                        z=(X[hh].reshape(len(hh),-1)@ca.ravel()+D)%mm
                        bad.extend((s,int(bi),int(mod)) for bi,mod in zip(hh[z!=0],mm[z!=0]))
                        if len(bad)>350: break
                    if len(bad)>350: break
                if not bad: ok=True; break
                local.extend(bad[i] for i in rng.choice(len(bad),min(120,len(bad)),replace=False))
            if not ok:
                print(lens,p,"extra denominator exponent",e,"trial not extended",flush=True)
                continue
            y,d=exact(a[:,ix],t-a@u)
            assert d%p and all(v%Q==0 for v in y)
            vec=u.astype(object)*d; vec[ix]+=y
            assert np.all(A.astype(object)@vec==b.astype(object)*p**e*d)
            raw=120*D*d
            while raw%p==0: raw//=p
            bound=gcd(bound,raw)
            print(lens,p,"EXACT p-integral extension, D",D,"Q",Q,
                  "nonautomatic cells",len(pool),"remaining denominator gcd",bound,flush=True)
            break
    print(lens,"matched bounded/unbounded-integral small pattern: final denominator gcd",
          bound,flush=True)

for ls in [(5,),(4,2)]: run(ls)
```
