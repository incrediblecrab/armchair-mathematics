```python
# A counted X supplies a graph of 16 actual witnesses t | (f(t)<<4).
# For t strictly below u, f(t) cannot be contained in f(u). Compute an
# exact lower bound on the weighted shattered profile forced by this graph.
# No restriction on the other members or on the ranks of the witnesses.
from itertools import permutations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def pmaps(r):
    return [np.array([sum(((x>>i)&1)<<p[i] for i in range(r))
                      for x in range(1<<r)], dtype=np.int32)
            for p in permutations(range(r))]

# States are maps on a base face of dimension r observed in l of the 5
# output coordinates. Quotient only by permutations, never by bit flips.
shapes = [(r,l) for r in range(5) for l in range(1,6)
          if l*(1<<r)<=16]
tables={}
for r,l in shapes:
    n=1<<r
    codes=np.arange(1<<(l*n),dtype=np.int32)
    vals=(codes[:,None]>>(l*np.arange(n,dtype=np.int32)))&((1<<l)-1)
    canon=codes.copy()
    for p in pmaps(r):
        for q in pmaps(l):
            v=np.zeros(len(codes),np.int32)
            for j in range(n):
                v |= q[vals[:,p[j]]]<<(l*j)
            np.minimum(canon,v,out=canon)
    reps,inv=np.unique(canon,return_inverse=True)
    tables[r,l]=(vals[reps],inv)

keys=[]; starts={}; bounds=[]
def new(key,lb=0,ub=1):
    keys.append(key);bounds.append((lb,ub));return len(keys)-1
for (r,l),(vs,inv) in tables.items():
    for k in range(5-r):
        starts[r,l,k]=len(keys)
        for i in range(len(vs)):
            new(('f',r,l,k,i))
# Law of the two opposite outputs on a d-face, observed in all 5 bits.
# Its full five-bit pair may NOT be comparable in the forward direction.
def pairtype(a,b,mask):
    return ((a&mask&~b).bit_count(),(a&b&mask).bit_count(),(b&mask&~a).bit_count())
pairs={}
for d in range(1,5):
    for k in range(5-d):
        pp={}
        for a in range(32):
            for b in range(32):
                if a&b==a or (k==0 and a==31) or (k+d==4 and not b): continue
                typ=pairtype(a,b,31)
                if typ not in pp: pp[typ]=(new(('pair',d,k,typ)),a,b)
        pairs[d,k]=pp
h={(a,b):new(('sh',a,b),int(b==0),1) for a in range(5) for b in range(5-a)}
miss={(a,b,i,j):new(('miss',a,b,i,j))
      for a,b in h for i in range(a+1) for j in range(b+1)}

er=[];ec=[];ed=[];eb=[]; ur=[];uc=[];ud=[];ub=[]
def row(terms,rhs=0,eq=False):
    rr,cc,dd,bb=(er,ec,ed,eb) if eq else (ur,uc,ud,ub)
    ix=len(bb)
    for j,w in terms:
        if w:rr.append(ix);cc.append(j);dd.append(w)
    bb.append(rhs)

for (a,b),v in h.items():
    row([(v,1)]+[(miss[a,b,i,j],comb(a,i)*comb(b,j))
                 for i in range(a+1) for j in range(b+1)],1,True)
    if a: row([(v,1),(h[a-1,b],-1)])
    if b: row([(v,1),(h[a,b-1],-1)])

for (r,l),(vs,inv) in tables.items():
    N=len(vs);n=1<<r; npat=1<<l
    inputs=pmaps(r);outputs=pmaps(l)
    # Under the symmetry of each table, all coordinate choices and both
    # input/output permutation actions have to be averaged when taking a
    # marginal. Choosing one coordinate of an orbit representative is wrong.
    reductions={}
    for mode in ('out','zero','one'):
        if mode=='out' and l==1 or mode!='out' and r==0:continue
        R,L=(r,l-1) if mode=='out' else (r-1,l)
        dest=tables[R,L][1]
        mats=[]
        if mode=='out':
            for j in range(l):
                z=(vs&((1<<j)-1))|((vs>>(j+1))<<j)
                mats.append(dest[np.bitwise_or.reduce(z<<(L*np.arange(n)),axis=1)])
        else:
            for j in range(r):
                ind=[x for x in range(n) if (x>>j)&1==int(mode=='one')]
                mats.append(dest[np.bitwise_or.reduce(vs[:,ind]<<(l*np.arange(len(ind))),axis=1)])
        reductions[mode]=(R,L,np.asarray(mats))
    # For every observed outside trace type, upper-bound the probability
    # that it was designated as the missing trace of a global set. Also
    # lower-bound shattering when the observed graph realizes every cell.
    tests={}
    for a in range(r+1):
        if a+l>4:continue
        from itertools import combinations
        As=[sum(1<<j for j in z) for z in combinations(range(r),a)]
        allcov=np.zeros(N,np.int32)
        cov={(i,j):np.zeros(N,np.int32) for i in range(a+1) for j in range(l+1)}
        for A in As:
            ok=np.ones(N,bool)
            for t in range(n):
                if t&A!=t:continue
                inds=[x for x in range(n) if x&A==t]
                bits=np.bitwise_or.reduce(np.int64(1)<<vs[:,inds],axis=1)
                ok&=bits==(1<<npat)-1
                for y in range(npat):
                    cov[t.bit_count(),y.bit_count()]+=((bits>>y)&1).astype(np.int32)
            allcov+=ok
        tests[a]=(len(As),allcov,cov)
    pc={}
    if r:
        for i,(a,b) in enumerate(zip(vs[:,0],vs[:,-1])):
            pc.setdefault(pairtype(int(a),int(b),npat-1),[]).append(i)
    for k in range(5-r):
        st=starts[r,l,k]
        row([(st+i,1) for i in range(N)],1,True)
        for mode,(R,L,arr) in reductions.items():
            ds=starts[R,L,k+int(mode=='one')]
            groups=[[] for _ in range(len(tables[R,L][0]))]
            for z in arr:
                for i,j in enumerate(z):groups[j].append(st+i)
            for j,g in enumerate(groups):
                row(list(Counter(g).items())+[(ds+j,-len(arr))],0,True)
        if r:
            pp=pairs[r,k]
            masks=[x for x in range(32) if x.bit_count()==l]
            laws={typ:Counter(pairtype(a,b,m) for m in masks) for typ,(_,a,b) in pp.items()}
            for T in set(pc)|set(t for law in laws.values() for t in law):
                row([(st+i,len(masks)) for i in pc.get(T,())]+
                    [(v,-laws[t][T]) for t,(v,a,b) in pp.items()],0,True)
        for a,(num,allcov,cov) in tests.items():
            row([(st+i,int(allcov[i])) for i in np.flatnonzero(allcov)]+[(h[a,l],-num)])
            for (i,j),cv in cov.items():
                den=num*comb(a,i)*comb(l,j)
                row([(st+z,int(cv[z])) for z in np.flatnonzero(cv)]+
                    [(miss[a,l,i,j],den)],den)
for P in pairs.values():row([(v,1) for v,a,b in P.values()],1,True)
def mesh(rr,cc,dd,bb):
    return coo_matrix((dd,(rr,cc)),shape=(len(bb),len(keys)),dtype=np.int64).tocsr()
E=mesh(er,ec,ed,eb);U=mesh(ur,uc,ud,ub)
print("orbit laws",[(s,len(t[0])) for s,t in tables.items()],
      "LP size",len(keys),E.shape[0],U.shape[0],flush=True)

# For the full family b<=h4, so weight 42 is always safe at rank four.
# Exact dual arithmetic after a floating-point proposal.
w=(252,224,189,144,42)
obj=np.zeros(len(keys),np.int64)
for (a,b),v in h.items():obj[v]=comb(4,a)*comb(5,b)*w[a+b]
fit=linprog(obj,A_ub=U,b_ub=ub,A_eq=E,b_eq=eb,bounds=bounds,
            method='highs',options={'time_limit':110})
print(fit.message,flush=True)
if fit.success:
    den=10**7
    y=np.rint(fit.eqlin.marginals*den).astype(np.int64)
    t=np.minimum(0,np.rint(fit.ineqlin.marginals*den)).astype(np.int64)
    mx=max(max(map(abs,map(int,y))),max(map(abs,map(int,t))))
    assert mx*(sum(map(abs,map(int,E.data)))+sum(map(abs,map(int,U.data))))<2**62
    residual=den*obj-E.T@y-U.T@t
    lo=sum(int(s)*int(v) for s,v in zip(eb,y))+sum(int(s)*int(v) for s,v in zip(ub,t))
    lo+=sum(int(v)*(a if v>=0 else b) for v,(a,b) in zip(residual,bounds))
    q=Fraction(lo,den)
    print("exact lower bound on sum(w_j h_j)-42b using original w:",q,
          "; pinned score >=1 requires |H| >=", -(-(q.numerator+q.denominator)//(252*q.denominator)))
    print("LP normalized shattered ranks at the proposal:",
          {s:round(sum(comb(4,a)*comb(5,b)*fit.x[v] for (a,b),v in h.items() if a+b==s),5)
           for s in range(5)})
```
