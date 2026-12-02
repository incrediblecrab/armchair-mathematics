```python
# Exact pinned test for every H consisting of two five-sets and any number
# of four-sets. Use all four choices of which upper members to retain.
# Solver output alone never closes a branch: verify a rational dual bound.
from collections import Counter
from itertools import product
from fractions import Fraction
import random, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

V=511
W=(252,224,189,144,84)
R4=[x for x in range(512) if x.bit_count()==4]
small=[x for x in range(512) if x.bit_count()<=4]
high=[sum(1<<x for x in range(512) if x>>j&1) for j in range(9)]
def sub(x):
    y=x
    while True:
        yield y
        if not y:break
        y=(y-1)&x
def classes(*pins):
    g=[V]
    for p in pins:g=[z for m in g for z in (m&p,m&~p) if z]
    return g
def shape(x,g):return tuple((x&m).bit_count() for m in g)
def matrix(rows,n):
    rr=[];cc=[];dd=[]
    for j,row in enumerate(rows):
        for i,k in row.items():
            if k:rr.append(j);cc.append(i);dd.append(k)
    return coo_matrix((dd,(rr,cc)),shape=(len(rows),n),dtype=np.int64).tocsr()
def collect(seq):
    z=Counter()
    for i,k in seq:z[i]+=k
    return z

def test(A,C,X,B):
    gs=classes(A,C,X,B)
    typ=[shape(x,gs) for x in range(512)]
    rep={t:x for x,t in enumerate(typ)}
    mult=Counter(typ)
    L=[a for a in R4 if (a&A)!=a and (a&C)!=a]
    assert B in L and not B&X and X&A==X and V^X not in (A,C)
    K=[(),(A,),(C,),(A,C)]
    ids={};bd=[]
    def var(key,lo=0,hi=1):
        if key not in ids:ids[key]=len(bd);bd.append((lo,hi))
        return ids[key]
    def z(a):return var(('z',typ[a]),int(a==B),1)
    def h(k,x):return var(('h',k,typ[x]))
    counts=Counter(z(a) for a in L)
    O=[];rhs=[];E=[];er=[]
    def le(seq,b=0):O.append(collect(seq));rhs.append(b)
    def eq(seq,b=0):E.append(collect(seq));er.append(b)
    def ownedless(k,x):
        return x.bit_count()==4 and any(x&a==x for a in K[k]) and V^x not in K[k]
    for t,x in rep.items():
        if x.bit_count()>4:continue
        pats=sorted({x&A,x&C})
        # Good states specify the exact set of missing F-traces, a subset
        # of the two supplied patterns. Bad states designate one missing
        # pattern that neither upper member can supply.
        good=[(frozenset(y for j,y in enumerate(pats) if m>>j&1),
               var(('good',t,m))) for m in range(1<<len(pats))]
        bad={y:var(('bad',t,y)) for y in sub(x) if y not in pats}
        eq([(v,1) for d,v in good]+[(v,1) for v in bad.values()],1)
        for k,G in enumerate(K):
            supplied={x&a for a in G}
            eq([(h(k,x),1)]+[(v,-1) for d,v in good if d<=supplied])
            for g in gs:
                b=x&g
                if b:le([(h(k,x),1),(h(k,x^(b&-b)),-1)])
        for y in sub(x):
            cell=[a for a in L if a&x==y]
            absent=[v for d,v in good if y in d]+([bad[y]] if y in bad else [])
            for j in {z(a) for a in cell}:
                le([(j,1)]+[(v,1) for v in absent],1)
            le([(v,1) for d,v in good if y not in d]+[(z(a),-1) for a in cell])
    eq([(h(3,X),1)],1)
    score=[]
    for k,G in enumerate(K):
        seq=[(j,252*m) for j,m in counts.items()]
        seq += [(h(k,x),mult[t]*(-W[x.bit_count()]+42*ownedless(k,x)))
                for t,x in rep.items() if x.bit_count()<=4]
        score.append(collect(seq))
        if k==0: le(seq)
        if k in (1,2):
            # Turn 13 certified score <= -42 for a single five-set when
            # b>0; otherwise the replayed base bound gives score <= 0.
            le(seq,-252)
            for x in rep.values():
                if ownedless(k,x):le(seq+[(h(k,x),42)],-252)
    # Downshift certificate. For each order and each retained core G,
    # |F|+|G| <= |Sh(F union G) intersect shift(L union G)|.
    # Averaging an order over the pin stabilizer gives orbit-count rows.
    # A sampled order contributes a VALID inequality; omitting orders
    # affects sharpness only, not the soundness of any dual bound.
    F=sum(1<<a for a in L)
    ambient=[F|sum(1<<a for a in G) for G in K]
    masks={t:sum(1<<x for x in small if typ[x]==t) for t in rep if sum(t)<=4}
    rng=random.Random(92173)
    orders=[tuple(j for g in p for j in range(9) if g>>j&1)
            for p in (gs,gs[::-1])]
    for _ in range(1100):
        p=list(range(9));rng.shuffle(p);orders.append(p)
    sig=[set() for _ in K]
    for p in orders:
        f=ambient.copy()
        for j in p:
            d=1<<j
            for k,v in enumerate(f):
                move=v&high[j]&~(v<<d)
                f[k]=(v^move)|(move>>d)
        for k,v in enumerate(f):sig[k].add(v)
    shiftrows=[];sr=[]
    for k,coll in enumerate(sig):
        seen=set()
        for v in coll:
            terms=tuple((h(k,rep[t]),w) for t,m in masks.items() if (w:=(v&m).bit_count()))
            assert sum(w for _,w in terms)==len(L)+len(K[k])
            if terms in seen:continue
            seen.add(terms)
            shiftrows.append(collect(list(counts.items())+[(j,-w) for j,w in terms]))
            sr.append(-len(K[k]))
    n=len(ids);P=matrix(O,n);S=matrix(shiftrows,n);E=matrix(E,n)
    rhs=np.array(rhs,np.int64);sr=np.array(sr,np.int64);er=np.array(er,np.int64)
    obj=np.zeros(n,np.int64)
    for j,w in score[3].items():obj[j]=w
    active=np.array([],np.int64)
    for it in range(15):
        M=vstack([P,S[active]],format='csr');mr=np.r_[rhs,sr[active]]
        sol=linprog(-obj,A_ub=M,b_ub=mr,A_eq=E,b_eq=er,bounds=bd,
                    method='highs',options={'time_limit':6})
        if not sol.success:return None,sol.message
        den=10**7
        u=np.maximum(0,np.rint(-sol.ineqlin.marginals*den)).astype(np.int64)
        y=np.rint(-sol.eqlin.marginals*den).astype(np.int64)
        assert max(int(abs(y).max()),int(u.max()))*max(
            int(np.abs(M).sum()),int(np.abs(E).sum()))<2**62
        rem=den*obj-M.T@u-E.T@y
        up=504*den+sum(int(a)*int(b) for a,b in zip(u,mr))+sum(int(a)*int(b) for a,b in zip(y,er))
        up+=sum(int(r)*(hi if r>0 else lo) for r,(lo,hi) in zip(rem,bd))
        val=Fraction(up,den)
        if up<den:return val,(n,len(active),it+1)
        res=S@sol.x-sr;viol=np.flatnonzero(res>1e-7)
        if not len(viol):break
        active=np.union1d(active,viol[np.argsort(res[viol])[-36:]])
    return val,(n,len(active),it+1)

A=31;branches=[]
for c in range(1,5):
    C=((1<<c)-1)|(((1<<(5-c))-1)<<5)
    # Relabel so that a full witness of X is A. Then X=A minus one
    # point. B is a compatible four-set in the five-point complement.
    seen=set()
    for X in R4:
        if X&A!=X or V^X in (A,C):continue
        for B in R4:
            if B&X or B&A==B or B&C==B:continue
            key=(shape(X,classes(A,C)),shape(B,classes(A,C,X)))
            if key not in seen:seen.add(key);branches.append((c,A,C,X,B))
print("pinned orbits",len(branches),flush=True)
closed=0;vals=[];start=time.monotonic()
for c,A,C,X,B in branches:
    if time.monotonic()-start>235:break
    val,info=test(A,C,X,B)
    print("intersection/core/X/B",c,(A,C),X,B,"rational upper",val,
          "LP vars/selected shifts/iterations or status",info,flush=True)
    if val is not None:
        vals.append(val)
        closed+=int(val<1)
print("certified infeasible",closed,"of",len(branches),
      "rational bounds obtained",len(vals),"largest",max(vals,default=None))
```
