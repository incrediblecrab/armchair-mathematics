```python
from math import comb
from itertools import product, combinations
import os, time
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog

# Test arbitrary support, not just almost-full support. Couple two exact
# local catalogs: (1) every section on a three-dimensional distinguished
# face and the entire block, (2) every restriction to a distinguished
# maximal chain. Neither catalog assumes symmetry among distinguished rows.
start = time.monotonic()
W = np.array([comb(9,r) for r in range(10)], dtype=np.int64)
pop = int.bit_count
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Largest block set shattered by the union of the indicated complete layers.
vc = np.full(1024,-1,dtype=np.int8)
for q in range(1024):
    for j in range(10):
        if all(q & (((1 << (10-j))-1) << t) for t in range(j+1)):
            vc[q] = j
        else:
            break

params = [(i,j) for i in range(4) for j in range(3-i,8-i)]
P = len(params)
base = np.array([C(3,i)*sum(C(4,k) for k in range(7-i-j))
                 for i,j in params], dtype=np.int64)
edge = np.array([[int(j==s)*C(3,i)*C(4,7-i-j) for i,j in params]
                 for s in range(8)],dtype=np.int64)
pen = np.array([3*C(7,7-j)*C(9,j) for j in range(8)],dtype=np.int64)
faces = [[np.array([a for a in range(8) if a&I==T])
          for T in range(8) if T&I==T] for I in range(8)]
byi = [[I for I in range(8) if pop(I)==i] for i in range(4)]

def catalog(q):
    ranks=[r for r in range(10) if q>>r&1]
    sub = np.array([p for p in product([-1]+ranks,repeat=4)
                    if all(p[a]<0 or p[b]<0 or p[a]>p[b]
                           for a,b in ((0,1),(0,2),(0,3),(1,3),(2,3)))],
                   dtype=np.int8)
    lower = np.where(sub<0,10,sub)
    caps = np.column_stack([np.min(lower[:,[a for a in range(4) if a&b==a]],axis=1)
                            for b in range(4)])
    feats=[]
    rawcount=validcount=0
    for st in range(0,len(sub),48):
        x,y=np.nonzero(np.all(caps[st:st+48,None,:]>sub[None,:,:],axis=2))
        t=np.column_stack((sub[st+x],sub[y]))
        rawcount+=len(t)
        masks=np.left_shift(1,np.maximum(t,0).astype(np.int16))*(t>=0)
        # For a fixed trace T on I, all rows extending T contribute their
        # ranks. Its block VC is vc[union]. Take the minimum over T.
        cap=np.column_stack([np.minimum.reduce(
            [vc[np.bitwise_or.reduce(masks[:,idx],axis=1)] for idx in fs])
            for fs in faces])
        keep=np.all(cap<=np.array([7-pop(I) for I in range(8)]),axis=1)
        t=t[keep];cap=cap[keep]
        validcount+=len(t)
        F=np.column_stack([(cap[:,byi[i]]>=j).sum(axis=1) for i,j in params]
                          +[(t==r).sum(axis=1) for r in range(10)]).astype(np.int8)
        feats.append(np.unique(F.view(np.dtype((np.void,F.shape[1]))).ravel()))
    uniq=np.unique(np.concatenate(feats))
    F=uniq.view(np.int8).reshape(-1,P+10).copy()
    print("catalog",hex(q),"ordered Sperner tables",rawcount,"VC<=7",validcount,
          "distinct coupled profiles",len(F),flush=True)
    return F

def chains(ranks):
    ans=[]
    for n in range(min(8,len(ranks))+1):
        for rs in combinations(ranks[::-1],n):
            for ks in combinations(range(8),n):
                vec=[0]*10
                for k,r in zip(ks,rs):
                    vec[r]=C(7,k)
                ans.append(vec)
    return np.unique(np.array(ans,dtype=np.int16),axis=0)

# For each local table H, bound
# 10|H| <= z + sum w_ij * (# distinguished I of size i shattering (I,j))
#                 + sum u_r * (# rows selecting r).
# Sum over the 16 faces for fixed three free coordinates, then average the
# free coordinates. Outside supports witnessing an inside (I,j) have VC at
# most a=7-i-j. Downshifting bounds their size by sum_{k<a} C(4,k) plus
# their number of shattered a-sets. Each latter shattering forces a global
# shattered seven-set. For each j, its fraction among global type (7-j,j)
# is common after averaging. Thus its net coefficient is edge*w-pen.
#
# The u_r can have either sign. Averaging over maximal distinguished chains
# charges C(7,k) at depth k, giving exactly the original sum of row prices.
def certify(Fall,q,seconds):
    deadline=time.monotonic()+seconds
    ranks=[r for r in range(10) if q>>r&1]
    off=[r for r in range(10) if not q>>r&1]
    F=Fall[~np.any(Fall[:,[P+r for r in off]],axis=1)] if off else Fall
    CH=chains(ranks)
    X=np.ascontiguousarray(F,dtype=np.float64)
    Y=np.ascontiguousarray(CH,dtype=np.float64)
    sizes=F[:,P:].astype(np.int64)@W
    # variables: nonnegative w, signed u (unused ranks fixed to 0),
    # local intercept z, chain intercept l, and eight positive parts.
    z=P+10; ell=z+1; f=ell+1; nv=f+8
    obj=np.r_[base,np.zeros(10),16,1,np.ones(8)]
    rows=[]; rhs=[]
    for j in range(8):
        line=np.zeros(nv);line[:P]=edge[j];line[f+j]=-1
        rows.append(line);rhs.append(pen[j])
    def addlocal(idx):
        for k in idx:
            line=np.zeros(nv);line[:z]=-X[k];line[z]=-1
            rows.append(line);rhs.append(-10*int(sizes[k]))
    def addchain(idx):
        for k in idx:
            line=np.zeros(nv);line[P:z]=Y[k];line[ell]=-1
            rows.append(line);rhs.append(0)
    activeL={int(np.argmax(sizes)),0};activeC={0}
    addlocal(sorted(activeL));addchain(sorted(activeC))
    bounds=[(0,100000)]*P+[(-10000,10000) if r in ranks else (0,0)
                            for r in range(10)]+[(0,None)]*(nv-z)
    # The finite variable box only restricts our choice of certificate.
    # Every reported bound is replayed with integers on the entire catalog.
    Q=10000; best=10**9; it=0; converged=False
    def worst(vals,active):
        bad=np.flatnonzero(vals>1.e-6)
        order=bad[np.argsort(vals[bad])[::-1][:24]]
        return [int(k) for k in order if k not in active]
    while time.monotonic()<deadline:
        it+=1
        sol=linprog(obj,A_ub=np.asarray(rows),b_ub=rhs,bounds=bounds,method="highs")
        if not sol.success:
            print("LP stopped",sol.message,flush=True)
            break
        w=np.maximum(0,np.rint(Q*sol.x[:P])).astype(np.int64)
        u=np.rint(Q*sol.x[P:z]).astype(np.int64)
        # Bounds are far below 2^53 here; BLAS integer-valued double dot
        # products are exact. Check the maxima a second time with int64.
        wu=np.r_[w,u]
        assert int(abs(wu).max())*8*(P+10)<2**50
        L=(10*Q*sizes-X@wu).astype(np.int64)
        Z=int(L.max())
        assert Z==10*Q*int(sizes[L.argmax()])-int(F[L.argmax()].astype(np.int64)@wu)
        K=int((CH.astype(np.int64)@u).max())
        num=16*Z+int(base@w)+K+int(np.maximum(0,edge@w-Q*pen).sum())-80080*Q
        best=min(best,num//Q)
        if best<5:break
        ix=worst(10*sizes-X@sol.x[:z]-sol.x[z],activeL)
        iy=worst(Y@sol.x[P:z]-sol.x[ell],activeC)
        if not ix and not iy:
            converged=True;break
        addlocal(ix);activeL.update(ix)
        addchain(iy);activeC.update(iy)
    return best,it,converged,len(F)

for v in (2,1,0,3):
    if time.monotonic()-start>235:break
    full=1023^(3<<v)
    H=catalog(full)
    # Remove further global block ranks, including the contiguous one-sided
    # cores left by aggressively pinning low-rank missing traces.
    subm=[full,full&~((1<<v)-1),full&~(1<<(v+2)),full&~(1<<9),
          full&~(1<<max(0,v-1)),full&~((1<<(v+1))-1)&~(1<<9)]
    subm += [q for q in range(1024) if q&~full==0 and q.bit_count()==5]
    done=[]
    for q in dict.fromkeys(subm):
        if time.monotonic()-start>263:break
        inherited=next(((m,b) for m,b in done if not q&~m and b<5),None)
        if inherited:continue
        ub,it,conv,n=certify(H,q,min(9,265-(time.monotonic()-start)))
        done.append((q,ub))
        if q in subm[:6]:
            print("v",v,"mask",hex(q),"Delta <=",ub,"iterations",it,
                  "relaxation converged",conv,"profiles",n,flush=True)
    exc=[(m,b) for m,b in done if b<5]
    covered=[q for q in range(1024) if not q&~full and any(not q&~m for m,b in exc)]
    print("v",v,"bounds tried",len(done),"excluded masks (downward closure)",
          len(covered),"/ 256; maximal certified masks and Delta bounds",
          [(hex(m),b) for m,b in exc if not any(n!=m and not m&~n for n,_ in exc)],
          flush=True)
```
