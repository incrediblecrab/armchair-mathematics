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
I=tuple(range(16))
def mul(g,h): return tuple(h[i] for i in g)
def perm(cs):
    g=list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]): g[i]=j
    return tuple(g)
def markedtype(g,i):
    seen=set(); ls=[]; L=0
    for j in I:
        if j in seen: continue
        cyc=[]
        while j not in seen:
            seen.add(j); cyc.append(j); j=g[j]
        ls.append(len(cyc))
        if i in cyc: L=len(cyc)
    return tuple(sorted(ls,reverse=True)),L
T=[perm([q]) for q in combinations(I,2)]
forb={mul(t,u) for j,t in enumerate(T) for u in T[:j]}
pr=np.array([1,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53],np.int64)
def code(q): return prod(int(pr[i]) for i in q)
Z=np.zeros((65537,7),np.int32)
for q in parts(16): Z[code(q)]=[chi(l,q) for l in shapes]
# Star[q,L] evaluates sum_{j != i} chi((i j)g) for i on an L-cycle of g.
# This is still transposition-harmonic since the sum of ALL swaps is central.
star=np.zeros((65537,17,7),np.int32)
for q in parts(16):
    for L in set(q):
        rest=list(q); rest.remove(L)
        dst=[]
        for a in range(1,L): dst.append((code(rest+[a,L-a]),1))
        for l,v in Counter(rest).items():
            rr=rest.copy(); rr.remove(l); dst.append((code(rr+[L+l]),l*v))
        assert sum(w for _,w in dst)==15
        star[code(q),L]=sum((w*Z[j].astype(np.int64) for j,w in dst),np.zeros(7,np.int64))
        cs=[]; off=0
        for l in [L]+rest: cs.append(tuple(range(off,off+l))); off+=l
        g=perm(cs)
        direct=sum((Z[code(markedtype(mul(perm([(0,j)]),g),0)[0])] for j in I[1:]),
                   np.zeros(7,np.int64))
        assert np.array_equal(direct,star[code(q),L])

def weak(n,k):
    if k==1: yield (n,)
    else:
        for a in range(n+1):
            for d in weak(n-a,k-1): yield (a,)+d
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
def elim(R,q):
    R=R.copy()%q; h=0; rec=[]; used=set()
    while h<len(R) and q>1:
        for j in range(R.shape[1]-1):
            if j in used: continue
            nz=np.flatnonzero(R[h:,j]%3)
            if not len(nz): continue
            i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
            row=R[h]*pow(int(R[h,j]),-1,q)%q
            idx=np.flatnonzero(R[h+1:,j])+h+1
            if len(idx): R[idx]=(R[idx]-R[idx,j,None]*row)%q
            rec.append((j,row,q)); used.add(j); h+=1
            if h==len(R): break
        if h==len(R): break
        assert np.all(R[h:,:-1]%3==0)
        if np.any(R[h:,-1]%3): return None
        R[h:]//=3; q//=3
    return rec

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
    base=np.array([factorial(m)//prod(l**v*factorial(v) for l,v in Counter(q).items())
                   for d,q in B],np.int64)
    size={s:base[h]*len(K)//(dm[sm[:,s]==s][:,h]==h).sum(0) for s,h in reps.items()}
    small={(int(s),int(b)):int(v) for s,h in reps.items() for b,v in zip(h,size[s]) if v<=60}
    cs=[]; j=0
    for l in lens: cs.append(tuple(range(j,j+l))); j+=l
    c=perm(cs)
    pin={key(g):Fraction(-1) for g in forb|{mul(u,c) for u in forb}}
    pin.update({key(I):Fraction(119),key(c):Fraction(119)})
    for q in small: pin.setdefault(q,Fraction(-1))
    extra=[]
    if k==5:
        for s,t in [((0,3,4,2,1),3),((0,4,1,2,3),1),((1,0,4,2,3),2),((1,3,4,0,2),4)]:
            for i in (0,t):
                extra.append((si[s],di[tuple(int(j==i) for j in range(k)),(1,)*(m-1)]))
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
    # Use one invariant anchor set per cycle of c, in addition to the basic characters.
    groups=[sum(1<<i for i in cyc) for cyc in cs]; nf=7*(1+len(groups))
    X=np.empty((len(B),len(cp),nf),np.int32)
    for j,q in enumerate(cp):
        v=rest.copy()
        for u in q: v*=pr[wm[u]]
        X[:,j,:7]=Z[v]
        for a,G in enumerate(groups,1):
            y=sum(((u&G).bit_count()*star[v,wm[u]].astype(np.int64) for u in q if u&G),
                  np.zeros((len(B),7),np.int64))
            assert abs(y).max()<2**31
            X[:,j,7*a:7*a+7]=y
    hs=sorted(range(len(S)),key=lambda h:rep[h])
    starts=np.flatnonzero(np.r_[True,np.diff(rep[hs])!=0])
    gi=np.repeat(np.arange(len(starts)),np.diff(np.r_[starts,len(hs)]))
    ih=[tuple(S[h].index(i) for i in range(k)) for h in hs]
    look={s:np.array([ci[cy[si[mul(S[s],u)]]] for u in ih]) for s in ss}
    @lru_cache(1200)
    def row(s,b):
        return np.add.reduceat(X[b,look[s]],starts,axis=0,dtype=np.int64).ravel()
    keys=sorted(pin); D0=lcm(*(v.denominator for v in pin.values()))
    A=np.array([row(*q) for q in keys],np.int64)
    b=np.array([int(D0*pin[q]) for q in keys],np.int64)
    rr=piv(A.T); a=A[rr]; tar=b[rr]
    print(lens,"star-extended dimension",A.shape[1],"small-pattern rank",len(rr),flush=True)
    rng=np.random.default_rng(180316+k)
    for e in range(5):
        D=D0*3**e; t=3**e*tar
        Q=1; v=120*D
        while v%3==0: v//=3; Q*=3
        rec=elim(np.c_[a,t],3**16)
        if rec is None or len(rec)!=len(rr) or any(q<Q for j,r,q in rec): continue
        ix=[j for j,r,q in rec]
        P=np.array([r%Q for j,r,q in rec],np.int64)
        cases={}
        for s,h in reps.items():
            mods=Q//np.gcd(Q,size[s]); take=mods>1
            if take.any(): cases[int(s)]=(h[take],mods[take])
        pool=[(s,int(bi),int(mod)) for s,(h,mods) in cases.items() for bi,mod in zip(h,mods)]
        local=[pool[i] for i in rng.choice(len(pool),min(160,len(pool)),replace=False)]
        ok=False
        for it in range(12):
            R=np.array([np.r_[row(s,bi),-D]*(Q//mod) for s,bi,mod in local],dtype=np.int64)
            rec2=elim(np.vstack([P,R]),Q)
            if rec2 is None: break
            u=np.zeros(a.shape[1],np.int64)
            for j,r,q in reversed(rec2): u[j]=(r[-1]-r[:-1]@u)%q
            bad=[]
            for s,(h,mods) in cases.items():
                ca=np.zeros((len(cp),nf),np.int64)
                np.add.at(ca,look[s],u.reshape(-1,nf)[gi])
                ca%=Q
                for j in range(0,len(h),360):
                    hh=h[j:j+360]; mm=mods[j:j+360]
                    y=(X[hh].reshape(len(hh),-1)@ca.ravel()+D)%mm
                    bad.extend((s,int(bi),int(mod)) for bi,mod in zip(hh[y!=0],mm[y!=0]))
                    if len(bad)>350: break
                if len(bad)>350: break
            if not bad: ok=True; break
            local.extend(bad[i] for i in rng.choice(len(bad),min(120,len(bad)),replace=False))
        if not ok:
            print(lens,"D",D,"Q",Q,"restricted congruence trial failed",len(local),flush=True)
            continue
        dmz=lambda a:DomainMatrix.from_list(a.tolist(),ZZ)
        y,den=dmz(a[:,ix]).solve_den(dmz((t-a@u)[:,None]),method="rref")
        yn=np.array([int(v[0]) for v in y.to_list()],object); den=int(den)
        g=reduce(gcd,(int(v) for v in yn),abs(den))
        yn=yn//g; den//=g
        assert den%3 and all(v%Q==0 for v in yn)
        vec=u.astype(object)*den; vec[ix]+=yn
        assert np.all(A.astype(object)@vec==b.astype(object)*3**e*den)
        raw=120*D*abs(den)
        while raw%3==0: raw//=3
        prev=243 if k==5 else 729
        print(lens,"exact 3-integral extension, same small counts as bounded witness:",
              "D",D,"Q",Q,"nonautomatic cells verified",len(pool),"exact pin equations",len(keys),
              "gcd with previous common count denominator",gcd(prev,raw),flush=True)
        return
    print(lens,"no matched 3-integral extension found in this trial",flush=True)
for ls in [(5,),(4,2)]: run(ls)
```
