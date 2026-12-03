```python
from math import comb, prod
from fractions import Fraction
from itertools import product
from pathlib import Path
import tempfile, time, gzip, json, hashlib
import numpy as np
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order
from scipy.optimize import linprog

out = Path(tempfile.mkdtemp(prefix="trade-triangles17-", dir="."))
start = time.monotonic()
print("certificate directory:", out.resolve(), flush=True)

def L(m,r):
    return sum(comb(m,i) for i in range(r+1))

def K(m,t):
    r,e = divmod(m-t,2)
    return (1 << e)*L(t+2*r,r)

def benchmark(p,q):
    n = p+q+17
    return [K(m,p)*K(n-m,q) for m in range(p,n-q+1)]

def exact_test(p,q,r):
    n = p+q+17
    suppliers = sorted(set((max(0,r-1),r,min(8,r+1))))
    cuts = sorted({0,n}|{p+2*h+i for h in suppliers for i in (0,1)})
    m = np.diff(cuts).astype(np.int16)
    cells = np.array(list(product(*(range(int(z)+1) for z in m))),np.int16)
    f = np.column_stack((np.zeros(len(cells),np.int16),cells.cumsum(axis=1)))
    def mask(h):
        j = cuts.index(p+2*h)
        return (f[:,j]>=p+h)&(f[:,-1]-f[:,j+1]<=8-h)
    P = mask(r)
    lo = mask(suppliers[0]) & ~P
    hi = mask(suppliers[-1]) & ~P & ~lo
    O = lo|hi
    X,Y = cells[O],cells[P]
    left = lo[O]
    I,J = len(X),len(Y)
    rank = X.sum(axis=1)
    def weight(x):
        return prod(comb(int(z),int(k)) for z,k in zip(m,x))
    wo = [weight(x) for x in X]
    wp = [weight(y) for y in Y]
    splits = benchmark(p,q)
    B = max(splits)
    assert sum(wp)==B
    def conflict(x,Z):
        return np.maximum(x+Z-m,0).sum(axis=1) < np.maximum(p,x.sum()+Z.sum(axis=1)-n+q)
    oo = np.array([conflict(x,X) for x in X])
    assert not oo[np.ix_(left,left)].any() and not oo[np.ix_(~left,~left)].any()
    assert not oo.diagonal().any()
    D = np.array([conflict(x,Y) for x in X])
    de,dp = np.nonzero(D)
    # First run the requested closure with shared deletion costs charged once.
    def closure(eligible):
        src,sink = I+J,I+J+1
        g = csr_matrix((np.r_[np.array(wo,dtype=np.int64)*eligible,wp,
                              np.full(len(de),sum(wo)+1,dtype=np.int64)],
                        (np.r_[np.full(I,src),I+np.arange(J),de],
                         np.r_[np.arange(I),np.full(J,sink),I+dp])),
                       shape=(sink+1,sink+1))
        assert g.data.max()<2**31
        ff = maximum_flow(g,src,sink)
        residual=g-ff.flow
        residual.eliminate_zeros()
        reach=np.zeros(sink+1,bool)
        reach[breadth_first_order(residual,src,return_predecessors=False)]=True
        ins=reach[:I]&eligible
        dels=D[ins].any(axis=0)
        gain=sum(wo[i] for i in np.flatnonzero(ins))-sum(wp[j] for j in np.flatnonzero(dels))
        assert gain==sum(wo[i] for i in np.flatnonzero(eligible))-int(ff.flow_value)
        return gain,ins
    relaxed,ins = closure(np.ones(I,bool))
    print("case", (n,p,q), "radius",r,"unrestricted partial-orbit root gain",relaxed,
          "incompatible optimizer cell pairs",int(oo[np.ix_(ins,ins)].sum()//2),flush=True)

    # Certify simultaneous obstructions involving an inside cell and
    # BOTH outside cells. For a conflicting triple of actual representatives,
    # average over all common block permutations. The three normalized
    # occupancies sum to <=1 even for an arbitrary, non-invariant family.
    # This can close exponentially many conflict branches with one certificate.
    classes = [(int(j),int(i),-1) for i,j in zip(de,dp)]
    def options(y,x):
        # Counts of ones of x inside y in each block, with x conflicting with y.
        mn = np.maximum(0,x+y-m)
        mx = np.minimum(x,y)
        budget = int(max(p,int(x.sum()+y.sum())-n+q)-1-mn.sum())
        assert budget>=0
        for increments in product(*(range(1+min(budget,int(delta))) for delta in mx-mn)):
            if sum(increments)<=budget:
                yield mn+increments
    for j,y in enumerate(Y):
        l = np.flatnonzero(D[:,j]&left)
        h = np.flatnonzero(D[:,j]&~left)
        if not len(l) or not len(h):
            continue
        def opts(ix):
            records = [(int(i),z) for i in ix for z in options(y,X[i])]
            return (np.fromiter((i for i,z in records),np.int32,len(records)),
                    np.array([z for i,z in records],np.int16))
        hu,H = opts(h)
        Hout = X[hu]-H
        for i in l:
            if not oo[i,h].any():
                continue
            flags = np.zeros(I,bool)
            thresh = np.maximum(p,rank[i]+rank[hu]-n+q)
            for u in options(y,X[i]):
                v = X[i]-u
                # With y fixed, independently minimize x_i intersection
                # x_k inside y and outside y in every block.
                least = (np.maximum(u+H-y,0)+np.maximum(v+Hout-(m-y),0)).sum(axis=1)
                flags[hu[least<thresh]]=True
            assert not (flags & ~oo[i]).any()
            classes.extend((j,int(i),int(k)) for k in np.flatnonzero(flags))

    # Each capacity unit of P can pay for one outside cell, or for two
    # incompatible outside cells sharing that product-cell price. Solve for
    # such a packing; the LP is only a certificate generator, never an oracle.
    mat = np.array(classes,np.int32)
    cols = np.arange(len(mat),dtype=np.int32)
    tr = mat[:,2]>=0
    z = len(mat)
    rr=np.r_[mat[:,0],J+mat[:,1],J+mat[tr,2],J+np.arange(I)]
    cc=np.r_[cols,cols,cols[tr],z+np.arange(I)]
    dd=np.r_[np.ones(z),-np.ones(z),-np.ones(tr.sum()),-np.ones(I)]
    A=coo_matrix((dd,(rr,cc)),shape=(I+J,z+I)).tocsr()
    sol=linprog(np.r_[np.zeros(z),np.ones(I)],A_ub=A,b_ub=np.r_[wp,-np.array(wo)],
                bounds=(0,None),method="highs")
    assert sol.success,sol.message

    # Independently reconstruct actual members. First min intersection with
    # the fixed product member, or enumerate overlaps as above for a triple.
    def literal(j,i,k):
        y,x = Y[j],X[i]
        ym = sum(((1<<int(v))-1)<<c for v,c in zip(y,cuts))
        for u in options(y,x):
            def actual(v,inside,opposite):
                a=0
                for c,width,yn,vn,inn in zip(cuts,m,y,v,inside):
                    c,width,yn,vn,inn=map(int,(c,width,yn,vn,inn))
                    ext=vn-inn
                    sc=c+(yn-inn if opposite else 0)
                    sd=c+yn+(width-yn-ext if opposite else 0)
                    a |= ((1<<inn)-1)<<sc
                    a |= ((1<<ext)-1)<<sd
                return a
            xm=actual(x,u,False)
            if k<0:
                return [ym,xm]
            for w in options(y,X[k]):
                zm=actual(X[k],w,True)
                if (xm&zm).bit_count()<p or (xm|zm).bit_count()>n-q:
                    return [ym,xm,zm]
        raise AssertionError(("unrealizable class",j,i,k))

    scale=10**7
    free=[v*scale for v in wp]
    cov=[0]*I
    cert=[]
    for col in np.flatnonzero(sol.x[:z]>1e-10):
        j,i,k=classes[col]
        mult=min(free[j],max(0,round(float(sol.x[col])*scale)))
        if not mult:
            continue
        representatives=literal(j,i,k)
        for ii,x in enumerate(representatives):
            counts=[((x>>a)&((1<<(b-a))-1)).bit_count() for a,b in zip(cuts,cuts[1:])]
            cell=Y[j] if ii==0 else X[i if ii==1 else k]
            assert counts==cell.tolist()
            assert all((x&y).bit_count()<p or (x|y).bit_count()>n-q
                       for y in representatives[:ii])
        free[j]-=mult
        cov[i]+=mult
        if k>=0:
            cov[k]+=mult
        cert.append([j,i,k,mult,representatives])
    deficit=sum(max(0,w*scale-c) for w,c in zip(wo,cov))
    # Add a singleton for each unpaid outsider; remaining P capacities
    # are singleton P classes. Floor only at the end, using integrality.
    upper=B+deficit//scale
    print("triangle certificate: edges, triangles, used classes, exact uncovered weight,"
          " integer gain upper bound:",len(de),int(tr.sum()),len(cert),
          str(Fraction(deficit,scale)),upper-B,flush=True)
    obj=dict(n=n,p=p,q=q,r=r,cuts=cuts,benchmark_by_split=splits,
             product=Y.tolist(),outside=X.tolist(),scale=scale,
             classes=cert,uncovered_numerator=deficit,upper=upper)
    raw=json.dumps(obj,separators=(",",":")).encode()
    file=out/f"{p}-{q}-{r}.json.gz"
    file.write_bytes(gzip.compress(raw,mtime=0))
    print("certificate SHA256 (uncompressed):",hashlib.sha256(raw).hexdigest(),flush=True)
    if upper==B:
        return

    # If the symmetrized certificate is insufficient, at least resolve
    # orbit-complete trades exactly by branching on an actual incompatible
    # optimizer pair. This sub-result does NOT exclude partial-cell trades.
    nodes=0
    branchlog=[]
    def visit(eligible):
        nonlocal nodes
        nodes+=1
        gain,x=closure(eligible)
        if gain<=0:
            branchlog.append(["cut",gain])
            return False
        ia=np.flatnonzero(x)
        bad=oo[np.ix_(ia,ia)]
        if not bad.any():
            surviving=np.vstack((X[x],Y[~D[x].any(axis=0)]))
            assert all(not conflict(y,surviving[h:]).any() for h,y in enumerate(surviving))
            actual=sum(weight(y) for y in surviving)
            assert actual==B+gain>max(benchmark(p,q))
            print("VERIFIED WIN",dict(n=n,p=p,q=q,cuts=cuts,cells=surviving.tolist(),
                                      weight=actual,split_counts=splits),flush=True)
            return True
        i=int(ia[np.argmax(bad@np.array(wo,dtype=np.int64)[ia])])
        # Every orbit-complete feasible support either omits i or omits ALL
        # of its neighbors. Do not select or exclude product cells by fiat.
        a=eligible.copy(); a[i]=False
        b=eligible & ~oo[i]
        branchlog.append(["omit-or-avoid-neighbors",i])
        return visit(a) or visit(b)
    won=visit(np.ones(I,bool))
    print("orbit-complete decision: visited flow nodes",nodes,"strict winner",won,flush=True)
    with gzip.open(out/f"branches-{p}-{q}-{r}.json.gz","wt") as f:
        json.dump(branchlog,f)

near=[]
for q in range(2,13):
    for p in range(2,q+1):
        bs=[2*L(p+2*h,h)*L(q+16-2*h,8-h) for h in range(9)]
        r,t=sorted(range(9),key=lambda h:-bs[h])[:2]
        if 0<r<8:
            near.append((Fraction(bs[r]-bs[t],bs[r]),p,q,r))
exact_test(4,4,4)
for _,p,q,r in sorted(near):
    if (p,q)==(4,4):
        continue
    if time.monotonic()-start>225:
        break
    exact_test(p,q,r)
print("elapsed seconds:",round(time.monotonic()-start,2),flush=True)
```
