```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix
warnings.filterwarnings("ignore",category=OptimizeWarning)
start=time.monotonic()
E=255
def sub(x,y):return x&y==x
def pts(g):return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k):return [sum(c) for c in combinations(pts(E),k)]
Q=[(17<<i)|(17<<j) for i,j in combinations(range(4),2) if (i,j)!=(0,2)]
L=masks(2);H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H;X=85
inc={l:[h for h in H if sub(l,h)] for l in L};ed={h:[l for l in L if sub(l,h)] for h in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))

def run(A,B,second=3,otherplane=6,verbose=False):
    # Keep the entire labeled (b,c) joint marginal on every incidence.
    # In particular the 12-b units of [l,E] capacity cannot be borrowed
    # from another realization of the same line profile.
    lo={g:0 for g in G};hi={g:second if g in L else otherplane for g in G}
    lo[A]=hi[A]=B
    for h in inc[A]:
        lo[h]=B;hi[h]=6
        for l in ed[h]:
            if l!=A:hi[l]=min(hi[l],6-B)
    for l in L:hi[l]=min([hi[l]]+[hi[h] for h in inc[l]])
    stab=[f for f in autos if f[A]==A]
    @lru_cache(None)
    def orb(*gs):return min(tuple(f[g] for g in gs) for f in stab)
    def groups(seq):return Counter(orb(g)[0] for g in seq).items()
    maps={};rhs=[];eqs=[]
    def row(k,v=0,eq=False):
        if k not in maps:maps[k]=len(rhs);rhs.append(v);eqs.append(eq)
        return maps[k]
    vol=row(("V",),-1727);tall=row(("T",),1);supp=row(("X",),1)
    @lru_cache(None)
    def match(l,h,b,c):return row(("a",*orb(l,h),b,c),eq=True)
    @lru_cache(None)
    def w(u,g):return row(("w",*orb(u,g)))
    obj=[];rr=[];cc=[];dd=[];blocks=[];labels=[]
    def col(v,items,label=None):
        j=len(obj);obj.append(v);labels.append(label)
        for i,k in items:
            if k:rr.append(i);cc.append(j);dd.append(k)
    def finish(i,n):
        if i==len(obj):raise AssertionError("empty factor")
        blocks.append((i,len(obj),n))
    for l,n in groups(L):
        a=len(obj);hs=inc[l];m=len(hs)-1
        # Interchangeable incidences need only a sorted tuple of c's.
        # These are orbit-summed marginal rows, so this is coefficient
        # deduplication, not a symmetry assumption on the actual divisor.
        hs=sorted(hs,key=lambda h:orb(l,h))
        same=[j>0 and orb(l,h)==orb(l,hs[j-1]) for j,h in enumerate(hs)]
        for b in range(lo[l],hi[l]+1):
            def extend(j,es,left):
                if j==len(hs):
                    d=left
                    st=[(vol,m*b**3-3*d*b*b),(supp,int(b>0 and sub(l,X)))]
                    st.extend((w(u,l),-b) for u in (0,)+pts(l))
                    st.extend((match(l,h,b,b+e),-1) for h,e in zip(hs,es))
                    col((1-d)*comb(b,2)+m*comb(b,3),st,(l,b,d))
                    return
                h=hs[j]
                for e in range(max(0,lo[h]-b,es[-1] if same[j] else 0),min(left,hi[h]-b)+1):
                    extend(j+1,es+(e,),left-e)
            extend(0,(),12-b)
        finish(a,n)
    for h,n in groups(H):
        a=len(obj);es=ed[h]
        stars=[[j for j,l in enumerate(es) if l&p] for p in pts(h)]
        dis=[(j,k) for j,k in combinations(range(len(es)),2) if not es[j]&es[k]]
        perms={tuple(es.index(f[l]) for l in es) for f in stab if f[h]==h}
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            if any(tuple(bs[j] for j in v)<bs for v in perms):continue
            low=max([lo[h]]+[sum(bs[j] for j in ix) for ix in stars]+[bs[j]+bs[k] for j,k in dis])
            for c in range(low,hi[h]+1):
                st=[(match(l,h,b,c),1) for l,b in zip(es,bs)]
                st.extend((w(u,h),-c) for u in (0,)+pts(h))
                st.extend([(vol,-c**3),(tall,int(c==6)),(supp,int(c>0 and sub(h,X)))])
                col(-comb(c,3),st,(h,c,0))
        finish(a,n)
    for u,n in groups((0,)+pts(E)):
        a=len(obj)
        for q in pts(E^u):col(0,[(w(u,g),1) for g in G if sub(u,g) and g&q])
        finish(a,12*n)
    R=len(rhs);N=len(obj)
    for j,(a,b,n) in enumerate(blocks):
        rr.extend([R+j]*(b-a));cc.extend(range(a,b));dd.extend([1]*(b-a))
    M=coo_matrix((dd,(rr,cc)),shape=(R+len(blocks),N),dtype=np.int64).tocsr()
    eq=np.flatnonzero(eqs);ge=np.flatnonzero(~np.array(eqs));er=np.r_[eq,np.arange(R,M.shape[0])]
    rhs=np.array(rhs+[n for a,b,n in blocks],dtype=np.int64);obj=np.array(obj,dtype=np.int64)
    sol=linprog(obj,A_ub=-M[ge],b_ub=-rhs[ge],A_eq=M[er],b_eq=rhs[er],bounds=(0,None),
                method="highs",options={"threads":1,"time_limit":8})
    if not sol.success:return (None,N)
    den=10**7;y=np.zeros(R,dtype=np.int64)
    y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
    y[eq]=np.rint(den*sol.eqlin.marginals[:len(eq)]).astype(np.int64)
    assert max(abs(int(i)) for i in y)*int(np.asarray(abs(M[:R]).sum(axis=0)).max())<2**53
    net=den*obj-M[:R].T@y
    total=165*den+sum(int(z)*int(k) for z,k in zip(y,rhs))
    total+=sum(n*int(net[a:b].min()) for a,b,n in blocks)
    if verbose:
        hist=defaultdict(Counter)
        for v,k in zip(sol.x,labels):
            if k is None or v<1e-8:continue
            g,b,d=k
            group="other lines" if g in L else "other planes"
            if g==A:group="heavy"
            if g in inc[A]:group="pencil planes"
            hist[group][(b,d if g in L and b>=2 else 0)]+=v
        print("diagnostic fractional optimum",
              {k:[(i,round(v,3)) for i,v in sorted(c.items())] for k,c in hist.items()},flush=True)
    return -((-total)//den),N

for B in (6,5):
    for A in [34,17,10,5,3]:
        if time.monotonic()-start>258:break
        print("t=6 heavy",A,B,"P lower bound, profiles",run(A,B,verbose=(A==34)),flush=True)
for B in (5,6):
    for cap in (3,4,5,6):
        if time.monotonic()-start>258:break
        print("t=6 heavy 34",B,"optional-plane cap",cap,
              "by other-line maximum cap 1,2,3",
              [run(34,B,second,cap) for second in (1,2,3)],flush=True)
```
