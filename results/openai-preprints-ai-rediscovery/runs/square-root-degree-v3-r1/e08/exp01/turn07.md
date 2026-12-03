```python
from math import comb, gcd, isqrt
from functools import reduce
from itertools import combinations
from time import monotonic
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

# Exact branch-and-bound for the still-open order-8 shell lattices.
# Pick conditional supporting hyperplanes by LP, but certify each cut
# using only integer arithmetic. Then process whole frontiers in batches.
# In particular, an LP status is NEVER taken as an infeasibility proof.
n=28
N=[comb(n,k) for k in range(n+1)]
w=[n+1-2*k for k in range(n+1)]
U=sum(x*abs(y) for x,y in zip(N,w))
G=[1,28,42,28,35,84,14,4,21,140,14,84,7,28,60]
def cd(a,b):return -((-a)//b)

def small_domains():
    edges=list(combinations(range(8),2))
    E={e:i for i,e in enumerate(edges)}
    swaps=[]
    for a in range(7):
        p=list(range(8));p[a],p[a+1]=p[a+1],p[a]
        swaps.append([1<<E[tuple(sorted((p[u],p[v])))] for u,v in edges])
    dom={}
    for k in range(6):
        rem={sum(1<<i for i in I) for I in combinations(range(n),k)}
        bits=1
        while rem:
            stack=[rem.pop()];count=0
            while stack:
                h=stack.pop();count+=1
                ii=[];z=h
                while z:
                    b=z&-z;ii.append(b.bit_length()-1);z-=b
                for p in swaps:
                    t=sum(p[i] for i in ii)
                    if t in rem:
                        rem.remove(t);stack.append(t)
            bits|=bits<<count
        arr=np.unpackbits(np.frombuffer(bits.to_bytes((bits.bit_length()+7)//8,"little"),
                                        dtype=np.uint8),bitorder="little")[:N[k]+1]
        dom[k]=dom[n-k]=arr
    return dom

dom=small_domains()
def run(D,seconds=50):
    start=monotonic()
    T=isqrt(D<<(2*n))+1
    B=[]
    for j in range(D+1):
        g=G[min(j,n-j)]
        row=[g*comb(n-j,k-j) if k>=j else 0 for k in range(n+1)]
        B.append(row+[sum(x*y for x,y in zip(w,row))])
    lo=[max(0,t-(U-T)//(2*a)) if a>0 else 0 for t,a in zip(N,w)]
    hi=[min(t,(U-T)//(-2*a)) if a<0 else t for t,a in zip(N,w)]
    lo.append(cd(T+(1<<n),2));hi.append((U+(1<<n))//2)
    for k in range(n+2):
        g=reduce(gcd,(row[k] for row in B))
        lo[k],hi[k]=cd(lo[k],g)*g,hi[k]//g*g
        if k in dom:
            inds=np.flatnonzero(dom[k][lo[k]:hi[k]+1])
            if not len(inds):return "empty domain",k
            a=lo[k];lo[k],hi[k]=a+int(inds[0]),a+int(inds[-1])
        if lo[k]>hi[k]:return "empty interval",k
    wid=[max(1,h-l) for l,h in zip(lo,hi)]
    mult=[max(1,(1<<36)//t) for t in wid]
    mat=sp.Matrix([[a*b for a,b in zip(row,mult)] for row in B])
    R,V=mat.lll_transform()
    assert abs(V.det())==1 and V*mat==R
    Z=(V*sp.Matrix(B)).tolist()
    Z=[[int(a) for a in row] for row in Z]
    m=D+1
    C=np.array(Z,dtype=float).T/np.array(wid)[:,None]
    A=np.vstack((C,-C))
    rhs=np.r_[np.array(hi)/wid,-np.array(lo)/wid]
    rows=list(zip(*Z))+[tuple(-x for x in t) for t in zip(*Z)]
    bounds=hi+[-x for x in lo]
    # Provable rough bounds on z for outward rounding of dual strips.
    _,_,perm=qr(C.T,pivoting=True,mode="economic")
    I=list(map(int,perm[:m]))
    M=sp.Matrix([rows[k] for k in I]).inv()
    box=[]
    for j in range(m):
        v=sum(abs(M[j,i])*max(abs(lo[k]),abs(hi[k])) for i,k in enumerate(I))
        box.append(int(sp.ceiling(v)))
    rng=np.random.default_rng(998+D)
    def lp(c,A,b):
        return linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method="highs-ds")
    points=[np.zeros(m)]
    # Vertices of the RELAXATION are used only to discover useful facets.
    for _ in range(65):
        q=lp(rng.normal(size=m),A,rhs)
        if q.success:points.append(q.x)
    if len(points)>2:
        for _ in range(12):
            i,j=rng.integers(1,len(points),size=2)
            points.append((points[i]+points[j])/2)
    Q=1<<19
    cuts=[{} for j in range(m)]
    def store(j,c,b):
        # c.z <= b, c[:j]=0. Normalize c[j] to +/-Q, rounding OUT.
        if not c[j] or any(c[:j]):return
        d=abs(c[j])
        co=[(a*Q+d//2)//d for a in c[j:]]
        er=sum(abs(d*t-a*Q)*x for t,a,x in zip(co,c[j:],box[j:]))
        bb=(b*Q+er)//d
        assert sum(abs(v)*t for v,t in zip(co,box[j:]))+abs(bb)<2**62
        key=tuple(co)
        cuts[j][key]=min(bb,cuts[j].get(key,bb))
    for row,h in zip(rows,bounds):
        j=next((i for i,x in enumerate(row) if x),None)
        if j is not None:store(j,row,h)
    # From a floating dual support, compute an exact conic combination.
    # Work in the much smaller scaled dual on the normalized LP rows,
    # round all multipliers to nonnegative integers, and absorb the tiny
    # residual in earlier coordinates with their certified coordinate bounds.
    for j in reversed(range(m)):
        obj=np.eye(j+1)[-1]
        for x in points:
            br=rhs-A[:,j+1:]@x[j+1:]
            for sg in (-1,1):
                q=lp(sg*obj,A[:,:j+1],br)
                if not q.success:continue
                lam=-q.ineqlin.marginals
                lam=lam/np.tile(wid,2)
                use=np.flatnonzero(lam>0)
                if not len(use):continue
                fac=(1<<54)/max(lam[use])
                ls=[max(0,int(round(a*fac))) for a in lam[use]]
                c=[sum(a*rows[k][h] for a,k in zip(ls,use)) for h in range(m)]
                b=sum(a*bounds[k] for a,k in zip(ls,use))
                b+=sum(abs(a)*v for a,v in zip(c[:j],box[:j]))
                c[:j]=[0]*j
                store(j,c,b)
    # Standard basis bounds ensure finite branching even if every LP failed.
    for j in range(m):
        for sg in (-1,1):
            c=[0]*m;c[j]=sg;store(j,c,box[j])
    # Deduplicate and compute exact attainable-domain tests on all columns
    # whose lower coordinates have already vanished.
    checks=[[] for _ in range(m)]
    for k in dom:
        j=next((i for i,row in enumerate(Z) if row[k]),None)
        if j is not None:checks[j].append(k)
    mats=[]
    for j in range(m):
        cp=[];cn=[]
        for c,b in cuts[j].items():
            (cp if c[0]>0 else cn).append(list(c[1:])+[b])
        mats.append((np.array(cp,dtype=np.int64),np.array(cn,dtype=np.int64)))
    print("prepared",D,"box",box,"strips",list(map(len,cuts)),
          "seconds",round(monotonic()-start,1),flush=True)
    total=leaves=passes=0;example=None
    sizes=[0]*m
    zmat=np.array(Z,dtype=np.int64)
    assert all(sum(abs(Z[j][k])*box[j] for j in range(m))<2**62 for k in range(n+2))
    def visit(j,S):
        nonlocal total,leaves,passes,example
        if monotonic()-start>seconds:raise TimeoutError
        total+=len(S)
        if j<0:
            leaves+=len(S)
            L=S@zmat
            ok=((np.array(lo)<=L)&(L<=np.array(hi))).all(axis=1)
            for k,ds in dom.items():
                ii=np.flatnonzero(ok)
                ok[ii]=ds[L[ii,k]].astype(bool)
            ix=np.flatnonzero(ok)
            passes+=len(ix)
            if len(ix):
                example=L[ix[0]].tolist()
                raise StopIteration
            return
        sizes[j]+=len(S)
        cp,cn=mats[j]
        for a in range(0,len(S),128):
            s=S[a:a+128]
            upper=np.min((cp[:,-1]-s@cp[:,:-1].T)//Q,axis=1)
            lower=-np.min((cn[:,-1]-s@cn[:,:-1].T)//Q,axis=1)
            nums=np.maximum(0,upper-lower+1)
            if not nums.sum():continue
            assert nums.max()<2000000
            i=np.repeat(np.arange(len(s)),nums)
            v=lower[i]+np.arange(len(i))-np.repeat(np.cumsum(nums)-nums,nums)
            ns=np.column_stack((v,s[i]))
            for k in checks[j]:
                y=ns@zmat[j:,k]
                ok=(0<=y)&(y<len(dom[k]))
                ii=np.flatnonzero(ok)
                ns=ns[ii[dom[k][y[ii]].astype(bool)]]
            if len(ns):visit(j-1,ns)
    status="exhausted"
    try:visit(D,np.empty((1,0),dtype=np.int64))
    except TimeoutError:status="time cap"
    except StopIteration:status="shell relaxation witness"
    return status,sizes,leaves,passes,example,round(monotonic()-start,2)

for D in (15,13,11):
    print("result",D,run(D,72),flush=True)
```
