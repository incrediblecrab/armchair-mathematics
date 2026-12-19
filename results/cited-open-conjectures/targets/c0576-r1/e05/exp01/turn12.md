```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from math import comb
import time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix, vstack, hstack, eye
warnings.filterwarnings("ignore", category=OptimizeWarning)
start=time.monotonic()
E=255
def sub(x,y): return x&y==x
def pts(g): return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k): return [sum(c) for c in combinations(pts(E),k)]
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

@lru_cache(None)
def compositions(n,k):
    if k==1:return np.array([[n]],dtype=np.int16)
    return np.concatenate([np.column_stack((np.full(len(cs),j,dtype=np.int16),cs))
                           for j in range(n+1) for cs in [compositions(n-j,k-1)]])

def run(A,B,t=6,scale=2):
    lo={g:0 for g in G};hi={g:t if g in H else t//2 for g in G}
    lo[A]=hi[A]=B
    for h in inc[A]:
        lo[h]=B
        for l in ed[h]:
            if l!=A:hi[l]=min(hi[l],t-B)
    stab=[f for f in autos if f[A]==A]
    @lru_cache(None)
    def orb(*gs):return min(tuple(f[g] for g in gs) for f in stab)
    def groups(seq):return Counter(orb(g)[0] for g in seq).items()
    maps={};rhs=[];eqs=[]
    def row(k,target=0,eq=False):
        if k not in maps:maps[k]=len(rhs);rhs.append(target);eqs.append(eq)
        return maps[k]
    vol=row(("V",),1-1728);tall=row(("T",),1);supp=row(("X",),1)
    @lru_cache(None)
    def w(u,g):return row(("w",*orb(u,g)))
    @lru_cache(None)
    def delta(l,b):return row(("d",*orb(l),b))
    @lru_cache(None)
    def match(l,h,b):return row(("m",*orb(l,h),b),eq=True)
    obj=[];rr=[];cc=[];dd=[];blocks=[]
    def col(v,items):
        j=len(obj);obj.append(v)
        for i,k in items:
            if k:rr.append(i);cc.append(j);dd.append(k)
    def finish(i,n):
        assert i<len(obj)
        blocks.append((i,len(obj),n))

    # Integer marginal configurations for the *simultaneous* interval
    # demands outside the forced core. The core is A for empty/endpoint
    # intervals and cl(A union {u}) otherwise. It consumes >= B. Pad
    # the outside weights to R=12-B. Round scale times cumulative weights
    # down in a cyclic order. This gives nonnegative integer tokens
    # totaling scale*R. For a nonempty proper subset of k circular runs,
    # its scaled weight differs from its token sum by strictly less than
    # k (also for the wraparound run, since the total is integral).
    # Thus an integer demand is <= floor((tokens+k-1)/scale).
    # Each tested order is valid on its own; no integral-witness premise.
    gates={g:[] for g in G};stats=[]
    for u,n in groups([0,*pts(E)]):
        core=A if not u or u&A else next(h for h in inc[A] if h&u)
        outside=pts(E^core)
        demands=[g for g in G if sub(u,g) and g&core==u and hi[g]>0]
        if not demands:continue
        ranges={g:range(max(1,lo[g]+1),hi[g]+1) for g in demands}
        for zorder in range(2):
            order=outside if not zorder else outside[::2]+outside[1::2]
            N=len(order);R=12-B
            tokens=compositions(R*scale,N)
            mat=np.array([[int(bool(g&p)) for g in demands] for p in order],dtype=np.int16)
            runs=(mat*(1-np.roll(mat,1,axis=0))).sum(axis=0)
            caps=(tokens@mat+np.maximum(0,runs-1))//scale
            # Keep one vector for each projected tuple of attainable tail
            # counts. Orbit-summed rows need only these counts.
            keys=sorted({(orb(u,g),j) for g in demands for j in ranges[g]})
            ix={k:i for i,k in enumerate(keys)}
            proj=np.zeros((len(tokens),len(keys)),dtype=np.int8)
            for i,g in enumerate(demands):
                for j in ranges[g]:
                    proj[:,ix[orb(u,g),j]]+=(caps[:,i]>=j)
            proj=np.unique(proj,axis=0)
            rows=[row(("cap",zorder,*ug,j)) for ug,j in keys]
            a=len(obj)
            for vec in proj:
                col(0,[(rows[i],int(vec[i])) for i in np.flatnonzero(vec)])
            finish(a,n);stats.append(len(proj))
            # Each physical (u,g) contributes one demand to its row.
            # Register only at the eventual representative of g, and
            # include *all* physical u from the selected u-orbit.
            for gu,_ in groups(G):
                for s in [0,*pts(gu)]:
                    if orb(s)[0]!=u:continue
                    for j in range(max(1,lo[gu]+1),hi[gu]+1):
                        key=(orb(s,gu),j)
                        if key in ix:gates[gu].append((j,rows[ix[key]]))
    for l,n in groups(L):
        a=len(obj);m=len(inc[l])-1
        for b in range(lo[l],hi[l]+1):
            st=[(vol,m*b**3-3*(12+m*b)*b*b),(delta(l,b),12+m*b),(supp,int(b>0 and sub(l,X)))]
            st.extend((w(u,l),-b) for u in (0,)+pts(l))
            st.extend((match(l,h,b),-1) for h in inc[l])
            st.extend((r,-1) for j,r in gates[l] if b>=j)
            col((-11-m*b)*comb(b,2)+m*comb(b,3),st)
        finish(a,n)
    for h,n in groups(H):
        a=len(obj);es=ed[h]
        stars=[[j for j,l in enumerate(es) if l&p] for p in pts(h)]
        dis=[(j,k) for j,k in combinations(range(len(es)),2) if not es[j]&es[k]]
        perms={tuple(es.index(f[l]) for l in es) for f in stab if f[h]==h}
        for bs in product(*(range(lo[l],hi[l]+1) for l in es)):
            if any(tuple(bs[j] for j in v)<bs for v in perms):continue
            low=max([lo[h]]+[sum(bs[j] for j in ix) for ix in stars]+[bs[j]+bs[k] for j,k in dis])
            con=[(match(l,h,b),1) for l,b in zip(es,bs)]
            dr=[delta(l,b) for l,b in zip(es,bs)]
            for c in range(low,hi[h]+1):
                st=con+[(w(u,h),-c) for u in (0,)+pts(h)]+[(r,-c) for r in dr]
                st.extend([(vol,-c**3+3*c*sum(b*b for b in bs)),(tall,int(t==c)),
                           (supp,int(c>0 and sub(h,X)))])
                st.extend((r,-1) for j,r in gates[h] if c>=j)
                col(-comb(c,3)+c*sum(comb(b,2) for b in bs),st)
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
                method="highs",options={"threads":1,"time_limit":5})
    if not sol.success:return None,N,sum(stats)
    den=10**6;y=np.zeros(R,dtype=np.int64)
    y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
    y[eq]=np.rint(den*sol.eqlin.marginals[:len(eq)]).astype(np.int64)
    assert max(abs(int(i)) for i in y)*int(np.asarray(abs(M[:R]).sum(axis=0)).max())<2**60
    net=den*obj-M[:R].T@y
    total=165*den+sum(int(z)*int(k) for z,k in zip(y,rhs))
    total+=sum(n*int(net[a:b].min()) for a,b,n in blocks)
    return -((-total)//den),N,sum(stats)

for B in (6,5):
    for A in sorted({min(f[l] for f in autos) for l in L},reverse=True):
        if time.monotonic()-start>252:break
        print("height 6; sole heavy (mask,height)",A,B,
              "integer P lower bound, total columns, interval columns",run(A,B),flush=True)
```
