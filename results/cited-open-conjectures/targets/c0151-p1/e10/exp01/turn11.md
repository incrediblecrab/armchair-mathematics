```python
import os
for s in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[s] = "1"
import itertools, math, time, zlib, base64, json, hashlib
import numpy as np
from scipy.optimize import linprog, minimize
from fractions import Fraction

# Branch on actual weights, rather than adding more cuts at unrelated
# pseudo-moments. Group false twins of the COMPLETION only: their total
# weights suffice for a common Gram witness; actual edges remain optional,
# including between individual members of two classes.
ids = [4346439257856,4385010472608,4385023114113,6558396442272,
       8770271172256,8778802699936,28546486977968,35132764323840,
       29626583478016,17041120524384,35119720213248,35132714778624,
       35132731293696,35124182675456,4385001876236]
def quotient(g):
    a = [sum(((g >> (j*(j-1)//2+i)) & 1) << j for j in range(i+1,10)) |
         sum(((g >> (i*(i-1)//2+j)) & 1) << j for j in range(i)) for i in range(10)]
    cls = list(dict.fromkeys(a))
    reps = [a.index(c) for c in cls]
    return np.array([[(c>>j)&1 for j in reps] for c in cls], dtype=int), [a.count(c) for c in cls]

def run(gid, deadline, archive=False):
    A, sizes = quotient(gid)
    n = len(A); pairs = list(itertools.combinations_with_replacement(range(n),2))
    ii,jj = np.array(pairs).T
    mul = 1+(ii!=jj).astype(int); dim=len(ii)
    def pack(a): return (a[ii,jj]+(ii!=jj)*a[jj,ii]).astype(np.int64)
    def unpack(x):
        a=np.empty((n,n));a[ii,jj]=a[jj,ii]=x;return a
    eye=np.eye(n,dtype=int); one=np.ones(n,dtype=int)
    W=np.array([pack(np.outer(e,one)) for e in eye])
    # All rows below have form a.U <= b. U is elementwise in [0,1].
    rows=[]; rhs=[]; desc=[]; seen=set()
    def add(a,b,tag):
        a=np.asarray(a,dtype=np.int64)
        d=math.gcd(int(np.gcd.reduce(abs(a))),abs(int(b))) or 1
        a=a//d;b=int(b)//d;key=(a.tobytes(),b)
        if key not in seen:
            seen.add(key);rows.append(a);rhs.append(b);desc.append(tag)
    add(mul,1,["norm",1]);add(-mul,-1,["norm",-1])
    # In a class of multiplicity s at least one actual cell has weight
    # >= w_class/s. Thus d_C >= 4/(9(1-w_class/s)).
    for i,s in enumerate(sizes):
        for k in (0,1,2,3,4,6):
            v=4*(s*(256-32*k)*one+256*eye[i])-9*s*(16-k)**2*A[i]
            for j in range(n):
                add(pack(np.outer(v,eye[j])),0,["degree",i,j,k])
    # Upper bounds that increase with inclusion of actual edges, unlike s+.
    ind=[t for t in range(1<<n) if all(not A[i,j] or not (t>>i&t>>j&1)
          for i,j in pairs)]
    col={0}; density=pack(A)
    add(3*density*(-9),-16,["4color-density"]) if any(
        ((1<<n)-1)==(a|b) for a in {x|y for x in ind for y in ind}
        for b in {x|y for x in ind for y in ind}) else None
    for chrom in (1,2,3):
        col={a|b for a in col for b in ind}
        for t in sorted(col):
            if any((t|1<<j) in col for j in range(n) if not t&1<<j):continue
            u=np.array([(t>>j)&1 for j in range(n)])
            add(pack(9*A*(np.outer(u,u)-chrom)),-4*chrom,["interlace",chrom,t])
    # Nonnegative Motzkin-Straus tests on the completion, not the subgraph.
    def tur(z):
        add(pack(np.outer(z,z)*(3*A-2)),0,["MS",z.tolist()])
    tur(one)
    for i in range(n):tur(one-eye[i])
    # A row-weighted Gram using stationarity and a signed legal replacement.
    # d_i=a_i/16, b_i=b0_i/16, C=ZZ^T/256, legal T_i excludes class i.
    # For optional edges take the worse squared term, separately by orientation.
    tf=[t for t in range(1<<n) if not any(all(t&1<<i for i in q)
        for q in itertools.combinations(range(n),3)
        if all(A[i,j] for i,j in itertools.combinations(q,2)))]
    legal=[np.array([[(t>>j)&1 for j in range(n)] for t in tf if not t&1<<i])
           for i in range(n)]
    def witness(Z,a,b0,T,sign):
        Z=np.asarray(Z,dtype=np.int64); T=np.asarray(T,dtype=np.int64)
        C=Z@Z.T-16*(b0*sign)[:,None]*T
        edgePlus=C+16*(a+b0)[:,None]
        h=(256//a)[:,None]*(C*C+A*np.maximum(0,edgePlus**2-C*C))
        masks=[sum(int(x)<<j for j,x in enumerate(t)) for t in T]
        add(4*65536*(a@W)-9*pack(h),0,
            ["witness",Z.tolist(),a.tolist(),b0.tolist(),masks,sign.tolist()])
    def generate(U,deep):
        w=U.sum(axis=1);s=np.sqrt(np.maximum(w,.00005))
        val,vec=np.linalg.eigh(s[:,None]*A*s)
        Z=(vec*np.sqrt(np.maximum(-val,0)))/s[:,None]+.001*np.eye(n)
        T=np.zeros_like(A);sign=one.copy();d=np.ones(n);b=np.zeros(n)
        witness(np.rint(16*Z),one*16,one*0,T,sign)
        for turn in range(2 if deep else 1):
            def obj(x):
                Z=x[:n*n].reshape(n,n);d=x[n*n:n*n+n];b=x[-n:]
                C=Z@Z.T-(b*sign)[:,None]*T; E=(d+b)[:,None];inv=1/d[:,None]
                # Smooth max only for discovery; the emitted rows use exact max.
                delta=E*(2*C+E);sq=np.sqrt(delta**2+1e-8)
                on=A*(1+delta/sq)/2
                Y=U*(C+on*E)*inv
                tail=U*(C*C+A*(delta+sq)/2)*inv
                g=2*np.sum(U*on*(C+E)*inv,axis=1)
                return (tail.sum()-4*w@d/9,
                        np.r_[(2*(Y+Y.T)@Z).ravel(),g-tail.sum(axis=1)/d-4*w/9,
                              g-2*np.sum(Y*(sign[:,None]*T),axis=1)])
            opt=minimize(obj,np.r_[Z.ravel(),d,b],jac=True,method="L-BFGS-B",
                    bounds=[(-3,3)]*(n*n)+[(1/16,8)]*n+[(0,8)]*n,
                    options={"maxiter":100,"ftol":1e-12})
            Z=opt.x[:n*n].reshape(n,n);d=opt.x[n*n:n*n+n];b=opt.x[-n:]
            a=2**np.clip(np.rint(np.log2(d)+4).astype(int),0,8)
            # Refine Z with the rounded row multipliers, instead of spoiling
            # the upper witness by changing denominators after optimization.
            d=a/16; b0=np.clip(np.rint(16*b),0,256).astype(int); b=b0/16
            def oz(z):
                f,g=obj(np.r_[z,d,b]);return f,g[:n*n]
            Z=minimize(oz,Z.ravel(),jac=True,method="L-BFGS-B",
                       bounds=[(-3,3)]*(n*n),options={"maxiter":50}).x.reshape(n,n)
            witness(np.rint(16*Z),a,b0,T,sign)
            if turn==0 and deep:
                C=Z@Z.T;on=A*(2*C+d[:,None]>=0)
                Y=U*(C/d[:,None]+on)
                for i,S in enumerate(legal):
                    v=S@Y[i];k=np.argmax(abs(v));T[i]=S[k]
                    sign[i]=1 if v[k]>=0 else -1
    generate(np.ones((n,n))/n**2,True)
    base=len(rows); nodes=0; proofs=[]; splits=[]; open_seeds=[]
    # Intervals use integers /256. Every local row is a nonnegative product
    # of two valid linear bounds on w. Branches cover their parent exactly.
    def local(lo,hi):
        aa=[];names=[]
        L=256*eye-lo[:,None]*one
        H=hi[:,None]*one-256*eye
        for i,j in pairs:
            for k,(a,b) in enumerate(((L[i],L[j]),(H[i],H[j]),(L[i],H[j]),(H[i],L[j]))):
                aa.append(-pack(np.outer(a,b)));names.append((i,j,k))
        return aa,names
    def solve(lo,hi,depth):
        nonlocal nodes
        nodes+=1
        aa,locnames=local(lo,hi)
        for it in range(5):
            H=np.array(rows+aa); bb=np.array(rhs+[0]*len(aa))
            sc=np.maximum(1,np.maximum(np.max(abs(H),axis=1),abs(bb)))
            r=linprog(np.r_[np.zeros(dim),1.],
                 A_ub=np.column_stack([H/sc[:,None],-np.ones(len(H))]),b_ub=bb/sc,
                 bounds=[(0,1)]*dim+[(0,2)],method="highs")
            if not r.success:raise RuntimeError(r.message)
            if r.fun>1e-9:
                L=10**17;num=0;res=[0]*dim;yy=[]
                for j in np.flatnonzero(r.ineqlin.marginals < -1e-14):
                    v=max(0,round(-float(r.ineqlin.marginals[j])*L/int(sc[j])))
                    if not v:continue
                    num+=v*int(bb[j])
                    for k in np.flatnonzero(H[j]):res[k]-=v*int(H[j,k])
                    yy.append((int(j) if j<len(rows) else list(locnames[j-len(rows)]),v))
                num+=sum(max(0,x) for x in res)
                if num<0:
                    proofs.append([lo.tolist(),hi.tolist(),yy,num]);return True
            U=unpack(r.x[:-1]);w=U.sum(axis=1);before=len(rows)
            val,vec=np.linalg.eigh(U)
            for v in vec[:,val< -1e-7].T:
                z=np.rint(40*v/max(abs(v))).astype(int)
                add(-pack(np.outer(z,z)),0,["PSD",z.tolist()])
            generate(U,it<2)
            if len(rows)==before or time.monotonic()>deadline:break
        if time.monotonic()>deadline or depth>=24:
            open_seeds.append((depth,np.rint(1000*w).astype(int).tolist()));return False
        # Branch where the moment relaxation most violates rank one.
        width=hi-lo
        err=np.max(abs(U-np.outer(w,w)),axis=1)
        k=int(np.argmax(np.where(width>=2,(width/256)**.5*(err+.00005),-1)))
        if width[k]<2:
            open_seeds.append((depth,np.rint(1000*w).astype(int).tolist()));return False
        cut=int(np.clip(round(256*w[k]),lo[k]+max(1,width[k]//4),hi[k]-max(1,width[k]//4)))
        lower=hi.copy();lower[k]=cut;upper=lo.copy();upper[k]=cut
        splits.append((depth,k,cut))
        left=solve(lo,lower,depth+1)
        if time.monotonic()>deadline:return False
        right=solve(upper,hi,depth+1)
        return left and right
    ok=solve(np.zeros(n,dtype=int),np.full(n,256),0)
    print(gid,"quotient",sizes,"certified all spanning subgraphs" if ok else "open",
          "nodes",nodes,"exact leaves",len(proofs),"rows",len(rows),
          "first open",open_seeds[:1],flush=True)
    if ok:
        used=sorted({j for _,_,ys,_ in proofs for j,y in ys if isinstance(j,int)})
        obj=[gid,[[j,desc[j]] for j in used],splits,proofs]
        data=zlib.compress(json.dumps(obj,separators=(",",":"),default=int).encode(),9)
        print("certificate bytes",len(data),"sha256",hashlib.sha256(data).hexdigest(),
              "weakest contradiction /10^17",max(p[-1] for p in proofs),flush=True)
        if archive and len(data)<10000:
            print("certificate-zlib-base85",base64.b85encode(data).decode(),flush=True)
    return ok

ordered=sorted(ids,key=lambda g:(len(quotient(g)[0]),ids.index(g)))
print("completion IDs and quotient sizes",[(g,len(quotient(g)[0])) for g in ordered],flush=True)
end=time.monotonic()+253; archived=False
for gid in ordered:
    if time.monotonic()>end-5:break
    success=run(gid,min(end,time.monotonic()+32),archive=not archived)
    archived |= success
```
