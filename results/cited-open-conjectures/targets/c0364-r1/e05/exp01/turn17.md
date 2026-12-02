```python
import itertools as it, math, time, hashlib
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
# One input has two columns of heights p>=q>0. The other input has
# unrestricted gaps. Work with the companion straight tableau of shape mu:
# entry i in row j means letter j in row i of nu/lambda.
# Empty skew rows can be deleted: across a deleted row there was no
# column comparison, so set the corresponding new gap to the lower
# row's entire length. This works homogeneously at every stretch.
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
I=[p for p in V if min(*p,8-sum(p))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
H=[]
for i,j in V:
    for k in range(3):
        q,r,s=[(i+D[l%6][0],j+D[l%6][1]) for l in (k,k-1,k+1)]
        if all(z in vi for z in (q,r,s)):
            h=[0]*45
            for z,c in (((i,j),1),(q,1),(r,-1),(s,-1)): h[vi[z]]=c
            H.append(h)
H=np.array(H,dtype=np.int64); A=H[:,[vi[p] for p in I]]
assert A.shape==(84,21)
def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7 and np.max(abs(z),initial=0)<10**8:
            return z.astype(np.int64)
    from fractions import Fraction
    w=[Fraction(float(y)).limit_denominator(10000) for y in x]
    q=math.lcm(*(y.denominator for y in w))
    return np.array([int(y*q) for y in w],dtype=object)
def rank(T):
    n=T.shape[1]; p=1009; M=T.copy()%p; piv=[]
    for j in range(n):
        k=len(piv); nz=np.flatnonzero(M[k:,j])
        if not len(nz): continue
        i=k+int(nz[0]); M[[i,k]]=M[[k,i]]
        w=M[k]*pow(int(M[k,j]),-1,p)%p
        M=(M-M[:,j,None]*w)%p; M[k]=w; piv.append(j)
    free=sorted(set(range(n))-set(piv))
    Z=np.zeros((n,len(free)),dtype=np.int64)
    Z[free,range(len(free))]=1; Z[piv,:]=-M[:len(piv),free]; Z=(Z+p//2)%p-p//2
    if not (T@Z).any(): return len(piv)
    from sympy.polys.matrices import DomainMatrix
    from sympy import ZZ
    return DomainMatrix.from_list(T.tolist(),ZZ).rank()
@lru_cache(maxsize=60000)
def dimension(mask):
    Z=A[np.unpackbits(np.frombuffer(mask,dtype=np.uint8))[:84].astype(bool)]
    if not len(Z): return 21
    r=linprog(np.r_[np.zeros(21),-np.ones(len(Z))],A_ub=np.c_[-Z,np.eye(len(Z))],
              b_ub=np.zeros(len(Z)),bounds=[(None,None)]*21+[(0,1)]*len(Z),method='highs')
    assert r.success
    v=rat(r.x[:21]); y=rat(-r.ineqlin.marginals); w=Z@v
    assert min(w)>=0 and min(y)>=0 and not (y@Z).any() and np.all((w>0)!=(y>0))
    return 21-rank(Z[y>0])

def pieces(delta,p,q):
    both=[i for i,n in enumerate(delta) if n==2]
    single=[i for i,n in enumerate(delta) if n==1]
    result=[]
    for left in it.combinations(single,p-len(both)):
        C=sorted(both+list(left)); E=sorted(both+[i for i in single if i not in left])
        if any(c>e for c,e in zip(C,E)): continue
        N=np.zeros((8,8),dtype=np.int64)
        for col in (C,E):
            for j,i in enumerate(col): N[i,j]+=1
        Y=N.cumsum(axis=1)
        need=np.max(Y[1:len(delta)]-np.pad(Y[:len(delta)-1,:-1],((0,0),(1,0))),axis=1)
        S=np.pad(Y.cumsum(axis=0),((1,0),(1,0)))
        v=np.array([S[i+j,j] for i,j in V])
        result.append((need,H@v,v,(tuple(C),tuple(E))))
    return result

def work(delta,p,q):
    m=len(delta); R=pieces(delta,p,q); base=len(R)
    if base<3: return 0,0,Counter(),None
    # If L_i >= delta[i+1], column strictness at this pair is
    # automatic for every real hive, not just for the base tableaux.
    grids=[range(max(0,b-a),b+1) for a,b in zip(delta,delta[1:])]
    G=np.array(list(it.product(*grids)),dtype=np.int64).reshape(-1,m-1)
    need=np.array([r[0] for r in R])
    keep=np.all(G[:,None,:]>=need[None,:,:],axis=2)
    select=keep.sum(axis=1)==3
    G=G[select]; keep=keep[select]
    if not len(G): return 0,0,Counter(),None
    ids=np.nonzero(keep)[1].reshape(-1,3)
    # Within one triple of integer hives, certify only the maximal gap
    # vectors. Every smaller fiber embeds by affine translation, with
    # its three specific hives carried to those of the larger one.
    seen={}; hist=Counter(); checked=0; bad=None
    for g,tri in zip(G[::-1],ids[::-1]):
        t=tuple(map(int,tri))
        prior=seen.setdefault(t,[])
        cover=next((key for h,key in prior if np.all(g<=h)),None)
        if cover is not None:
            hist[cover]+=1; continue
        la=np.zeros(8,dtype=np.int64)
        la[:m-1]=g[::-1].cumsum()[::-1]
        L=np.r_[0,la.cumsum()]
        shift=H@np.array([L[i+j] for i,j in V])
        slack=np.array([R[j][1]+shift for j in t])
        assert min(slack.ravel())>=0
        allzero=slack.sum(axis=0)==0
        d=dimension(np.packbits(allzero).tobytes())
        x,y,z=[R[j][2] for j in t]
        u=y-x; v=z-x; k=int(np.flatnonzero(u)[0])
        aff=1+int(np.any(u[k]*v-v[k]*u))
        # If the three hives affinely span the fiber, their mean is
        # relatively interior. An extra active inequality of an anchor
        # then proves that anchor is not relatively interior.
        if d==aff:
            inside=sum(np.array_equal(s==0,allzero) for s in slack)
        else:
            inside=sum(21-rank(A[s==0])==d for s in slack)
        key=(d,aff,int(inside))
        checked+=1
        if d>=3 or (d==2 and inside):
            bad=(la.tolist(),[int(i<p)+int(i<q) for i in range(8)],
                 (la+np.array(list(delta)+[0]*(8-m))).tolist(),key,[R[j][3] for j in t])
            return len(G),checked,hist,bad
        # All faces of codimension one through an anchor stay supporting
        # under containment. With the affine hull fixed, a boundary
        # anchor cannot turn into a relative-interior one.
        if d==aff: prior.append((g,key))
        hist[key]+=1
    return len(G),checked,hist,bad

total=Counter(); hist=Counter(); dg=hashlib.sha256(); stopped=False
for m in (8,7,6,5,4,3,2):
    sizes=Counter(); local=Counter(); last=None
    for delta in it.product((1,2),repeat=m):
        for p in range((sum(delta)+1)//2,min(m,sum(delta)-1)+1):
            q=sum(delta)-p
            if time.monotonic()-start>252: stopped=True; break
            a,b,z,bad=work(delta,p,q); last=(delta,p,q)
            sizes['families']+=1; sizes['base three']+=a; sizes['maximal checked']+=b
            local.update(z); dg.update(repr((last,a,b,sorted(z.items()))).encode())
            if bad is not None:
                print("SURVIVOR: actual partitions, dimension certificate, column pairs",bad,flush=True)
                stopped=True; break
        if stopped: break
    total.update(sizes); hist.update(local)
    print("nonempty rows",m,"complete",not stopped,"last",last,"counts",dict(sizes),
          "(fiber dimension,affine rank of integer hives,relative-interior count)",sorted(local.items()),
          "tangent templates",dimension.cache_info(),"seconds",round(time.monotonic()-start,1),flush=True)
    if stopped: break
print("total",dict(total),"histogram",sorted(hist.items()),"digest",dg.hexdigest())
```
