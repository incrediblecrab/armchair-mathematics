```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack
import time, warnings
from scipy.optimize import OptimizeWarning
warnings.filterwarnings("ignore", category=OptimizeWarning)
start=time.monotonic()

E=255
def sub(x,y): return x&y==x
def pts(s): return tuple(1<<i for i in range(8) if s>>i&1)
def masks(k): return [sum(c) for c in combinations(pts(E),k)]
legs=[17<<i for i in range(4)]
X=85
Q=[i|j for i,j in combinations(legs,2) if i|j!=X]
L=masks(2)
H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
inc={l:tuple(h for h in H if sub(l,h)) for l in L}
edges={h:tuple(l for l in L if sub(l,h)) for h in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))

def C(x,k): return comb(x,k)
def cases(t):
    # The heavy lines are a matching, pairwise noncoplanar, and have
    # total weight <=12. All-light cases are excluded by turn 7.
    light=t//2
    matches={():True}
    out=[]
    for n in range(1,13//(light+1)+1):
        for ls in combinations(L,n):
            if any(l&j or any(sub(j,h) for h in inc[l]) for l,j in combinations(ls,2)):continue
            for bs in product(range(light+1,t+1),repeat=n):
                if max(bs)<4 or sum(bs)>12:continue
                key=tuple(sorted(zip(ls,bs)))
                if key in matches:continue
                matches.update((tuple(sorted((f[l],b) for l,b in key)),True) for f in autos)
                out.append(key)
    return sorted(out,key=lambda a:(-sum(b for l,b in a),-max(b for l,b in a),a))

# An exact finite-state marginal relaxation. The plane state contains
# all its labeled line heights; a line state contains its own height.
# Conditional [L,E] budgets are enforced separately for each b, not
# just on the mean. The nine rational witness vectors on [u,E] enforce
# every demand simultaneously on the mean. Orbit sums preserve every
# integral feasible point by averaging over the heavy-set stabilizer.
def price(t,key):
    heavy=dict(key);light=t//2
    stab=[f for f in autos if all(heavy.get(f[l])==b for l,b in key)]
    @lru_cache(None)
    def orbit(*gs): return min(tuple(f[g] for g in gs) for f in stab)
    def groups(seq):
        q=Counter(orbit(g)[0] for g in seq)
        return sorted(q.items())
    def globub(g):
        return min([t,12-sum(b for l,b in key if not l&g)]
                   +[12-b for l,b in key if (l&g).bit_count()==1])
    blo={l:heavy.get(l,0) for l in L}
    bhi={l:heavy[l] if l in heavy else
         min([light,globub(l)]+[t-b for j,b in key if any(sub(j,h) for h in inc[l])])
         for l in L}
    clo={h:max(blo[l] for l in edges[h]) for h in H}
    chi={h:globub(h) for h in H}
    if any(clo[h]>chi[h] for h in H) or max(chi.values())<t:return 10000
    # Row keys: all but the incidence-marginal equalities have sense >=.
    rows={};rhs=[];eqflag=[]
    def row(k,target=0,eq=False):
        if k not in rows:
            rows[k]=len(rhs);rhs.append(target);eqflag.append(eq)
        return rows[k]
    vol=row(("V",),1-1728);tall=row(("T",),1);supp=row(("X",),1)
    @lru_cache(None)
    def agree(l,h,b):return row(("a",*orbit(l,h),b),eq=True)
    @lru_cache(None)
    def delta(l,b):return row(("d",*orbit(l),b))
    @lru_cache(None)
    def witness(u,g):return row(("w",*orbit(u,g)))
    blocks=[];rr=[];cc=[];dd=[];obj=[]
    def column(p,items):
        idx=len(obj);obj.append(p)
        for r,v in items:
            if v:rr.append(r);cc.append(idx);dd.append(v)
    def finish(lo,n):
        if lo==len(obj):return False
        blocks.append((lo,len(obj),n));return True
    for l,n in groups(L):
        lo=len(obj);m=len(inc[l])-1
        wr=[witness(u,l) for u in (0,)+pts(l)]
        for b in range(blo[l],bhi[l]+1):
            if sum(clo[h] if clo[h]>b else b for h in inc[l])>12+m*b:continue
            st=[(vol,m*b**3-3*(12+m*b)*b*b),(delta(l,b),12+m*b),
                (supp,int(b>0 and sub(l,X)))]
            st.extend((w,-b) for w in wr)
            st.extend((agree(l,h,b),-1) for h in inc[l])
            column((1-12-m*b)*C(b,2)+m*C(b,3),st)
        if not finish(lo,n):return 10000
    for h,n in groups(H):
        lo=len(obj);es=edges[h];wr=[witness(u,h) for u in (0,)+pts(h)]
        stars=[[i for i,l in enumerate(es) if l&p] for p in pts(h)]
        disj=[(i,j) for i,j in combinations(range(len(es)),2) if not es[i]&es[j]]
        # Quotient plane states by the stabilizer of the representative;
        # only coefficients on orbit-summed constraints enter this LP.
        perms={tuple(es.index(f[l]) for l in es) for f in stab if f[h]==h}
        for bs in product(*(range(blo[l],bhi[l]+1) for l in es)):
            if any(tuple(bs[j] for j in perm)<bs for perm in perms):continue
            cmin=max([clo[h]]+[sum(bs[i] for i in a) for a in stars]
                      +[bs[i]+bs[j] for i,j in disj])
            if cmin>chi[h]:continue
            s2=sum(b*b for b in bs);sc=sum(C(b,2) for b in bs)
            con=[(agree(l,h,b),1) for l,b in zip(es,bs)]
            dr=[delta(l,b) for l,b in zip(es,bs)]
            for c in range(cmin,chi[h]+1):
                st=con+[(w,-c) for w in wr+dr]+[(vol,-c**3+3*c*s2),
                    (tall,int(c==t)),(supp,int(c>0 and sub(h,X)))]
                column(-C(c,3)+c*sc,st)
        if not finish(lo,n):return 10000
    for u,n in groups((0,)+pts(E)):
        lo=len(obj)
        for q in pts(E^u):
            column(0,[(witness(u,g),1) for g in L+H if sub(u,g) and g&q])
        finish(lo,12*n)
    R=len(rhs);N=len(obj)
    for k,(a,z,n) in enumerate(blocks):
        rr.extend([R+k]*(z-a));cc.extend(range(a,z));dd.extend([1]*(z-a))
    A=coo_matrix((dd,(rr,cc)),shape=(R+len(blocks),N),dtype=np.int64).tocsr()
    eq=np.flatnonzero(eqflag);ge=np.flatnonzero(~np.array(eqflag))
    er=np.r_[eq,np.arange(R,A.shape[0])]
    rhs=np.array(rhs+[n for a,z,n in blocks],dtype=np.int64)
    obj=np.array(obj,dtype=np.int64)
    opt={"threads":1,"time_limit":5}
    sol=linprog(obj,A_ub=-A[ge],b_ub=-rhs[ge],A_eq=A[er],b_eq=rhs[er],
                bounds=(0,None),method="highs",options=opt)
    if not sol.success:
        # A phase-I column can repair every non-block row at a penalty;
        # all original feasible points use none. Its dual is priced on
        # the ORIGINAL columns. No floating 'infeasible' is counted.
        a=A[ge];b=A[er];u=len(ge);v=len(eq)
        G=hstack([-a,-eye(u),coo_matrix((u,2*v))],format="csr")
        B=vstack([eye(v),coo_matrix((len(blocks),v))],format="csr")
        J=hstack([b,coo_matrix((b.shape[0],u)),B,-B],format="csr")
        sol=linprog(np.r_[obj,np.full(u+2*v,1000)],A_ub=G,b_ub=-rhs[ge],
                    A_eq=J,b_eq=rhs[er],bounds=(0,None),method="highs",options=opt)
    if not sol.success:return None
    den=10**6
    y=np.zeros(R,dtype=np.int64)
    y[ge]=np.maximum(0,np.rint(-den*sol.ineqlin.marginals)).astype(np.int64)
    y[eq]=np.rint(den*sol.eqlin.marginals[:len(eq)]).astype(np.int64)
    # Verify arithmetic is safely inside int64, then price every state.
    mx=max(abs(int(z)) for z in y)
    assert mx*int(np.max(np.asarray(abs(A[:R]).sum(axis=0))))<2**60
    net=den*obj-A[:R].T@y
    total=165*den+sum(int(y[i])*int(rhs[i]) for i in range(R))
    total+=sum(n*int(net[a:z].min()) for a,z,n in blocks)
    return -((-total)//den)

for t in (5,6):
    cs=cases(t)
    print("height",t,"heavy matching orbits",len(cs),flush=True)
    stat=defaultdict(list);unresolved=[];done=0
    for i,k in enumerate(cs):
        if time.monotonic()-start>270:break
        v=price(t,k);done+=1
        typ=tuple(sorted((b for l,b in k),reverse=True))
        stat[typ].append(v)
        if v is None or v<0:unresolved.append((k,v))
        if (i+1)%30==0:print("priced",t,i+1,"open",len(unresolved),
                               "seconds",round(time.monotonic()-start,1),flush=True)
    print("t",t,"processed",done,"of",len(cs),"exact lower bounds by heavy multiset",
          [(k,len(v),min((a for a in v if a is not None),default=None),
            sum(a is not None and a>=0 for a in v)) for k,v in sorted(stat.items())],
          "open first 12",unresolved[:12],flush=True)
```
