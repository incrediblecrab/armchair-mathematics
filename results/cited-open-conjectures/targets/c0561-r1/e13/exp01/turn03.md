```python
from math import comb
from itertools import permutations
from collections import Counter
import random, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Correction to turn 2: the maximal-chain DP memoization signature omitted
# depth, although its multiplier was C(7,depth). Its exclusions are not
# certificates. Here every numerical LP bound is checked in integer arithmetic.
R = range(128)
W = [comb(9,r) for r in range(10)]
B = [1 << a for a in R]
D = 1023
dn = [[a^(1<<i) for i in range(7) if a>>i&1] for a in R]
up = [[a^(1<<i) for i in range(7) if not a>>i&1] for a in R]
fac = []
for I in R:
    tmp = {}
    for a in R:
        tmp[a&I] = tmp.get(a&I,0) | B[a]
    fac.append(tuple(tmp.values()))
ts = {k:[(I,comb(9,k-I.bit_count()),tuple(
    ((1<<(10-k+I.bit_count()))-1)<<v for v in range(k-I.bit_count()+1)))
    for I in R] for k in (7,8)}
digits = [tuple(i for i in range(10) if m>>i&1) for m in range(1024)]
def members(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x

def propagate(raw, holes):
    ds=list(raw)
    hi=[9]*128
    for a in R:
        c=min((hi[b] for b in dn[a]),default=9)
        if a not in holes:
            ds[a] &= (1<<(c+1))-1
            if not ds[a]: return None
            c=ds[a].bit_length()-2
        hi[a]=c
    lo=[0]*128
    for a in reversed(R):
        f=max((lo[b] for b in up[a]),default=0)
        if a not in holes:
            ds[a] &= ~((1<<f)-1)
            if not ds[a]: return None
            f=(ds[a]&-ds[a]).bit_length()
        lo[a]=f
    return tuple(ds)

LOW=[sum(B[a] for a in R if not a>>i&1) for i in range(7)]
lev=[sum(B[a] for a in R if a.bit_count()==k) for k in range(8)]
rng=random.Random(7091703)
orders=[tuple(range(7)),tuple(reversed(range(7)))]
for _ in range(22):
    p=list(range(7));rng.shuffle(p);orders.append(tuple(p))
def shift(row,i):
    l=row&LOW[i]; u=(row>>(1<<i))&LOW[i]
    return (l|u)|((l&u)<<(1<<i))

def joint(ds):
    # Shift the nine block points FIRST. Each occupied row is a SINGLE
    # layer (not a union of its possible layers). Its shifted row consists
    # of ballot sets through min(r,9-r), hence admits the following envelope.
    env=[sum(B[a] for a,m in enumerate(ds) if any(s<=r<=9-s for r in digits[m]))
         for s in range(5)]
    out=set()
    for order in orders:
        low=0; terms=[]
        for s,row in enumerate(env):
            for i in order: row=shift(row,i)
            ballot=comb(9,s)-(comb(9,s-1) if s else 0)
            low+=ballot*(row&sum(lev[:7-s])).bit_count()
            terms.extend((I,ballot) for I in members(row&lev[7-s]))
        out.add((low,tuple(sorted(terms))))
    return sorted(out)

def bound(ds,holes):
    by={}
    for a,m in enumerate(ds):
        if m: by[m]=by.get(m,0)|B[a]
    cache={}
    def possible_forced(inter):
        if inter not in cache:
            p=f=0
            for m,where in by.items():
                if m&inter:
                    p|=where
                    if not m&~inter: f|=where
            cache[inter]=p,f
        return cache[inter]

    gaps={}
    for k in (8,7):
        for I,mult,ints in ts[k]:
            g=[]; certainly_missing=False
            for inter in ints:
                p,f=possible_forced(inter)
                for face in fac[I]:
                    if not (p&face):
                        certainly_missing=True;break
                    if not (f&face):
                        g.append(tuple((a,ds[a]&inter) for a in members(p&face)))
                if certainly_missing:break
            if k==8 and not certainly_missing and not g:
                return -1000000,'forced8',None
            gaps[k,I]=None if certainly_missing else tuple(set(g))

    c=[]; byrow=[]
    def var(coef=0):
        c.append(coef);return len(c)-1
    for a in R:
        byrow.append({r:var(10*W[r]) for r in digits[ds[a]]})
    h=[var(-3*mult) for _,mult,_ in ts[7]]
    slack=var(-1000000)
    rr=[];cc=[];vv=[];rhs=[]
    def add(terms,b):
        idx=len(rhs);rhs.append(b)
        for t,v in terms:
            rr.append(idx);cc.append(t);vv.append(v)
    def rowterms(a,sel=1023,sign=1):
        return [(t,sign) for r,t in byrow[a].items() if (1<<r)&sel]

    for a in R:
        if not ds[a]: continue
        add(rowterms(a),1);add(rowterms(a,sign=-1),-1)
        # Covers of the induced distinguished poset, including across holes.
        front=set(dn[a]); covered=set()
        while front:
            b=front.pop()
            if b in covered:continue
            covered.add(b)
            if not ds[b]:front.update(dn[b]);continue
            for r in digits[ds[a]]:
                if min(digits[ds[b]])>r:continue
                add(rowterms(a, D^((1<<r)-1))+
                    rowterms(b, D^((1<<(r+1))-1),-1),0)

    miss={}
    for k in (8,7):
        for I,_,_ in ts[k]:
            g=gaps[k,I]
            if g is None:
                if k==7:add([(h[I],1)],0)
                continue
            terms=[(slack if k==8 else h[I],-1)]
            for cell in g:
                if cell not in miss:
                    z=var();miss[cell]=z
                    for a,m in cell:add([(z,1)]+rowterms(a,m),1)
                terms.append((miss[cell],-1))
            add(terms,-1)
    sizes=[(t,W[r]) for a in R for r,t in byrow[a].items()]
    for low,coeff in joint(ds):
        add(sizes+[(h[I],-m) for I,m in coeff]+[(slack,-16000)],low)

    A=coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                 shape=(len(rhs),len(c))).tocsr()
    b=np.asarray(rhs,dtype=np.int64);c=np.asarray(c,dtype=np.int64)
    sol=linprog(-c,A_ub=A,b_ub=b,bounds=(0,1),method='highs',
                options={'time_limit':4.0})
    if not sol.success:return None,'LP unfinished',None
    # For 0<=z<=1 and Az<=b, Q*c*z <= b*y + sum (Q*c-A^T*y)_+.
    # Sparse products use int64; certify an absolute overflow bound first.
    Q=100000
    y=np.maximum(0,np.rint(-sol.ineqlin.marginals*Q)).astype(np.int64)
    assert (int(y.max())*(sum(abs(v) for v in vv)+sum(abs(t) for t in rhs))
            +Q*sum(abs(int(t)) for t in c)) < 2**62
    residual=Q*c-A.T@y
    ub=(int(b@y)+int(np.maximum(0,residual).sum()))//Q-80080
    choices=[(abs(sol.x[t]-.5),-W[r],a,r) for a in R if len(byrow[a])>1
             for r,t in byrow[a].items()]
    return ub,'joint-LP',min(choices)[2:] if choices else None

def exact(ds,k):
    total=0
    for I,m,ints in ts[k]:
        if all(len({a&I for a in R if ds[a]&inter})==1<<I.bit_count()
               for inter in ints):
            total+=m
    return total

def search(H,v,budget,timeout):
    holes=frozenset(H); deadline=time.monotonic()+timeout
    pending=[(tuple(0 if a in holes else D^(3<<v) for a in R),None)]
    leaves=Counter();nodes=0;root=None;best=-1000000
    while pending and nodes<budget and time.monotonic()<deadline:
        raw,inherited=pending.pop()
        ds=propagate(raw,holes);nodes+=1
        if ds is None:leaves['order']+=1;continue
        ub,why,branch=bound(ds,holes)
        if nodes==1:root=ub
        if ub is None:return 'open',nodes,root,leaves,None
        if inherited is not None:ub=min(ub,inherited)
        if ub<5:
            leaves[why]+=1;best=max(best,ub);continue
        if branch is None:
            size=sum(W[m.bit_length()-1] for m in ds if m)
            h7=exact(ds,7);h8=exact(ds,8);delta=10*(size-8008)-3*h7
            if not h8 and delta>=5:return 'hit',nodes,root,leaves,(ds,size,h7,delta)
            leaves['direct']+=1;continue
        a,r=branch
        for m in (ds[a]^(1<<r),1<<r):
            child=list(ds);child[a]=m;pending.append((tuple(child),ub))
    return ('open' if pending else 'excluded'),nodes,root,leaves,None

start=time.monotonic()
jobs=[(tuple(sorted({0,(1<<t)-1})),v) for t in (0,1,2,3,4,5,6,7) for v in (0,1)]
# Three actual holes, not assumed symmetric: orbit representatives of
# {empty,a,b} indexed by the two sizes and intersection size.
seen=set()
for a in range(1,128):
    for b in range(a+1,128):
        sig=(*sorted((a.bit_count(),b.bit_count())),(a&b).bit_count())
        if sig not in seen:
            seen.add(sig)
            jobs.extend([((0,a,b),v) for v in (0,1)])
print("jobs",len(jobs),flush=True)
stats=Counter();opens=[];rootbounds=Counter()
for H,v in jobs:
    left=260-(time.monotonic()-start)
    if left<5:break
    res,n,root,pr,hit=search(H,v,35,min(6,left))
    stats[len(H),res]+=1;rootbounds[len(H),root]+=1
    if len(H)<=2 or res!='excluded':
        print(H,v,res,"nodes",n,"root bound",root,"leaves",dict(pr),flush=True)
    if res=='open':opens.append((H,v))
    if hit:
        ds,size,h7,delta=hit
        print("SECTION",size,h7,delta,[(a,m.bit_length()-1) for a,m in enumerate(ds) if m],flush=True)
        break
print("counts",dict(stats),"open",opens,"root bounds",dict(rootbounds),flush=True)
```
