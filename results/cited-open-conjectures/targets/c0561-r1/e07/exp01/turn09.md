```python
# Pinned feasibility relaxation on every coordinate subcube simultaneously.
# A nonpositive rational dual bound certifies the original branch, not just
# a class of symmetric families: variables are averages over relabelings.
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction
from functools import lru_cache
import time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def sub(m):
    a=m
    while True:
        yield a
        if not a: break
        a=(a-1)&m

def test(i,j,c):
    X=15; V=511
    a=((1<<i)-1)<<4
    B=(((1<<c)-1)<<4)|(((1<<(j-c))-1)<<(4+i))
    A=X|a
    G=[g for g in (A&B,A&~B,B&~A,V&~(A|B)) if g]
    assert (B&X)==0 and (B&A).bit_count()==c
    ids={}; reps=[]; bounds=[]
    @lru_cache(None)
    def coord(m):
        return tuple((m&g).bit_count() for g in G)
    def var(key,rep):
        if key not in ids:
            ids[key]=len(reps);reps.append(rep);bounds.append([0,1])
        return ids[key]
    @lru_cache(None)
    def h(J,U,S):
        return var(('h',coord(J),coord(U),coord(S)),(J,U,S))
    def bonus(S):
        return var(('b',coord(S)),None)
    def unowned(S):
        return var(('u',coord(S)),None)
    def z(a): return h(0,a,0)
    def cap(v,lo,hi):
        b=bounds[v];b[0]=max(b[0],lo);b[1]=min(b[1],hi)
        assert b[0]<=b[1]
    allowed=[v for v in range(512) if all(v==p or (v&p) not in (v,p) for p in (A,B))]
    for v in range(512): cap(z(v),int(v in (A,B)),int(v in allowed))
    JUs=[]
    for J in range(512):
        for U in sub(V^J):
            vid=h(J,U,0)
            if reps[vid]!=(J,U,0): continue
            JUs.append((J,U))
            for S in sub(J):
                if S.bit_count()<=4: h(J,U,S)
    # All coefficients are integers. Every variable has finite [0,1] bounds.
    rr=[];cc=[];dd=[];bb=[]
    def row(terms,rhs=0):
        C=Counter()
        for v,w in terms: C[v]+=w
        ix=len(bb)
        for v,w in C.items():
            if w: rr.append(ix);cc.append(v);dd.append(w)
        bb.append(rhs)
    for J,U in JUs:
        r=J.bit_count()
        if not r: continue
        S0=h(J,U,0)
        cand=[v for v in allowed if v&~J==U]
        forced=[v for v in (A,B) if v&~J==U]
        # Independent local bounds on the number of selected vertices,
        # obtained by the exact smaller-dimensional checks and 1-point lifts.
        tot=((1,), (1,), (1,1), (1,2), (1,3,2), (1,4,5),
             (1,5,9,5),(1,6,14,14),(1,7,20,28,14),(1,8,27,48,42))[r]
        from math import lcm
        ws=[Fraction(w,comb(r,s)) for s,w in enumerate(tot)]
        den=lcm(*(w.denominator for w in ws))
        terms=[(z(v),den) for v in cand]
        terms += [(h(J,U,S),-int(den*ws[S.bit_count()])) for S in sub(J)
                  if S.bit_count()<len(ws)]
        row(terms)
        # Exact vector of possible/forced trace cells, including cells made
        # empty by a pin whose own mask lies outside this subcube.
        for S in sub(J):
            if S.bit_count()>4: continue
            v=h(J,U,S)
            if reps[v]!=(J,U,S):continue
            n=1<<S.bit_count()
            cap(v,int(len({f&S for f in forced})==n),int(len({f&S for f in cand})==n))
            if S:
                cells=[h(J^S,U|T,0) for T in sub(S)]
                for w in set(cells):row([(v,1),(w,-1)])
                row([(w,1) for w in cells]+[(v,-1)],n-1)
            for p in set(next((b for b in sub(J&g) if b and not b&(b-1)),0) for g in G):
                if not p:continue
                if S&p:
                    row([(v,1),(h(J,U,S^p),-1)])
                else:
                    l=h(J^p,U,S); t=h(J^p,U|p,S)
                    row([(l,1),(v,-1)]);row([(t,1),(v,-1)])
                    if S.bit_count()<4:
                        row([(l,1),(t,1),(v,-1),(h(J,U,S|p),-1)])
                    if S==0: row([(v,1),(l,-1),(t,-1)])
            # Representatives of p must be taken separately inside and
            # outside S, even when p is in the same symmetry block.
            for g in G:
                m=S&g
                if m:
                    p=m&-m; row([(v,1),(h(J,U,S^p),-1)])
                m=(J^S)&g
                if m:
                    p=m&-m;l=h(J^p,U,S);t=h(J^p,U|p,S)
                    row([(l,1),(v,-1)]);row([(t,1),(v,-1)])
                    if S.bit_count()<4:
                        row([(l,1),(t,1),(v,-1),(h(J,U,S|p),-1)])
                    if not S:row([(v,1),(l,-1),(t,-1)])
    four=[s for s in range(512) if s.bit_count()==4]
    done=set()
    for S in four:
        b=bonus(S); u=unowned(S)
        if b in done:continue
        done.add(b);v=h(V,0,S)
        row([(b,1),(v,-1)]);row([(b,1),(u,-1)])
        row([(b,1),(z(S),1),(h(V^S,S,0),-1)])
        row([(b,1),(z(V^S),1),(h(V^S,0,0),-1)])
        row([(u,-1),(z(S),-1),(z(V^S),-1)],-1)
        for p in (S,V^S):row([(u,1),(z(p),1)],1)
        row([(v,1),(b,-1),(z(S),-1),(z(V^S),-1)])
        row([(v,1),(u,1),(b,-1)],1)
    # There is at least one counted X in the orbit prescribed by these pins.
    row([(bonus(s),-1) for s in four if s&A==s and not s&B],-1)
    row([(z(v),5) for v in allowed]+[(unowned(s),1) for s in four],630)
    w=(252,224,189,144,84)
    base=[(z(v),252) for v in allowed]+[(h(V,0,s),-w[s.bit_count()]) for s in range(512)
                                         if s.bit_count()<=4]
    row(base+[(bonus(s),6) for s in four])
    obj=np.zeros(len(reps),np.int64)
    for v,k in base+[(bonus(s),42) for s in four]:obj[v]+=k
    M=coo_matrix((dd,(rr,cc)),shape=(len(bb),len(reps)),dtype=np.int64).tocsr()
    rhs=np.array(bb,np.int64); bd=np.array(bounds,np.int64)
    sol=linprog(-obj,A_ub=M,b_ub=rhs,bounds=bd,method='highs',options={'time_limit':45})
    if not sol.success:
        print((i,j,c),sol.message,flush=True);return
    # Any nonnegative dual multipliers work: pay for residual coefficients
    # using the exact box bounds, without relying on HiGHS's optimality claim.
    den=10**7
    dual=np.maximum(0,np.rint(-sol.ineqlin.marginals*den)).astype(np.int64)
    assert int(dual.max())*sum(abs(int(x)) for x in M.data)<2**63
    rem=den*obj-M.T@dual
    up=int(rhs@dual)+sum(int(v)*int(hi if v>0 else lo) for v,(lo,hi) in zip(rem,bd))
    q=Fraction(up,den)
    print((i,j,c),"vars/rows",M.shape[1],M.shape[0],"certified integer upper",q.numerator//q.denominator,
          "rational upper",str(q),"LP objective",round(-sol.fun,4),flush=True)

start=time.monotonic()
for k in [(1,4,0),(1,4,1),(2,2,0),(2,2,1),(3,2,0),(3,2,1),(1,2,0),
          (1,2,1),(3,3,1),(2,3,0),(2,3,1),(2,3,2)]:
    if time.monotonic()-start>235: break
    test(*k)
```
