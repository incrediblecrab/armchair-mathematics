```python
from math import comb, isqrt
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog

# Repair the failed prime-axis shortcut and extend the continuous-ratio search.
# First try ONLY sparse, Boolean-lifted identities. No rank computation needed.
@lru_cache(None)
def primes(n):
    return tuple(r for r in range(2,n+1)
                 if all(r%d for d in range(2,isqrt(r)+1)))

@lru_cache(None)
def axis(n):
    k=primes(n+1)[-1]-1
    w=[comb(n,l)*(n-2*l) for l in range(n+1)]
    if sum(map(abs,w))**2<=4**n*k:
        return k
    # In the exceptional small sizes lower-bound the degree of a
    # gain-carrying slice by its actual minimum, rather than prime-1.
    assert n<=20
    for d in range(k,n+1):
        col=[tuple((-1)**(j-l)*comb(j,l) if j>=l else 0
                   for j in range(d+1,n+1)) for l in range(n+1)]
        def half(lo,hi):
            H=[((0,)*(n-d),0)]
            for l in range(lo,hi):
                H += [(tuple(x+y for x,y in zip(z,col[l])),a+w[l]) for z,a in H]
            return H
        L={}
        m=(n+1)//2
        for z,a in half(0,m):
            L[z]=max(L.get(z,a),a)
        if any((v:=L.get(tuple(-x for x in z))) is not None and v+a>0
               for z,a in half(m,n+1)):
            assert sum(map(abs,w))**2<=4**n*d
            return d

@lru_cache(None)
def stencil(n,r):
    a=[1]; s=1; steps=[]
    while n:
        n,h=divmod(n,r)
        for _ in range(h):
            a=[v-w for v,w in zip([0]*s+a,a+[0]*s)]
            steps.append(s)
        s*=r
    return tuple(a),Counter(d for s in steps for d in range(1,s+1) if s%d==0),len(steps)

@lru_cache(None)
def wal(n,i):
    return tuple(sum((-1)**h*comb(i,h)*comb(n-i,k-h)
                     for h in range(max(0,k-n+i),min(i,k)+1))
                 for k in range(n+1))

@lru_cache(maxsize=2)
def data(p,q):
    wp=np.array([comb(p,l) for l in range(p+1)],dtype=np.int64)
    wq=np.array([comb(q,k) for k in range(q+1)],dtype=np.int64)
    return (np.outer(wp*(p-2*np.arange(p+1)),wq).ravel(),
            np.outer(wp,wq*(q-2*np.arange(q+1))).ravel())

@lru_cache(maxsize=16)
def system(p,q,cut,full):
    gen={}
    def add(ax,ay):
        x,fx,_=ax; y,fy,_=ay
        gen[x,y]=(fx,fy)
    rev=tuple(sum(i<h for h in cut) for i in range(p+1))
    for r in primes(max(p,q)+1):
        for j in range(q+1):
            ay=stencil(j,r)
            for i in range(cut[j],p+1):
                ax=stencil(i,r)
                e=ax[2]+ay[2]
                if e and 2**(e-1)<r:
                    add(ax,ay)
        for P,Q,first,trans in ((p,q,cut,False),(q,p,rev,True)):
            s=r
            while s<=Q:
                i=first[s]; d=i-1
                if 0<i<=P and r>=3 and (3*d<min(P+1,r) or
                                         (P+1>=r and 2*d<r-1)):
                    x,y=stencil(1,r),stencil(s,r)
                    add(y,x) if trans else add(x,y)
                s*=r

    ids=[]; vals=[]; ptr=[0]; scales=[]; keep=[]
    def emit(offset,idx,coeff,scale):
        ids.extend(offset+h for h in idx)
        vals.extend(coeff); ptr.append(len(ids)); scales.append(scale)
    for (x,y),(fx,fy) in sorted(gen.items(),key=lambda z:sum(map(len,z[0]))):
        if any(a<=fx and b<=fy for a,b in keep):
            continue
        keep.append((fx,fy))
        nz=[(h*(q+1)+v,a*b) for h,a in enumerate(x) if a
                            for v,b in enumerate(y) if b]
        idx,coeff=zip(*nz); scale=max(map(abs,coeff))
        for l in range(p+2-len(x)):
            for k in range(q+2-len(y)):
                emit(l*(q+1)+k,idx,coeff,scale)
    if full:
        for j in range(q+1):
            for i in range(cut[j],p+1):
                row=np.outer(wal(p,i),wal(q,j)).ravel()
                idx=np.flatnonzero(row)
                emit(0,idx,row[idx],int(abs(row).max()))
    if not scales:
        return None
    C=csr_matrix((np.array(vals,dtype=np.int64),ids,ptr),
                 shape=(len(scales),(p+1)*(q+1)))
    scales=np.array(scales,dtype=np.int64)
    E=C.astype(float)
    E.data/=np.repeat(scales,np.diff(C.indptr))
    return C,E,scales

stats=Counter()
def bound(p,q,cut,c,full):
    sys=system(p,q,cut,full)
    box=int(abs(c).sum())
    if sys is None:
        return box
    C,E,scale=sys
    H=int(max(abs(c)))
    opt=linprog(-c/H,A_eq=E,b_eq=np.zeros(len(scale)),bounds=(-1,1),
                method='highs',options={'time_limit':2.0})
    stats['full LP' if full else 'sparse LP']+=1
    if not opt.success:
        stats['no dual']+=1
        return box
    D=2**44
    y=[round(-v*H*D/int(s)) for v,s in zip(opt.eqlin.marginals,scale)]
    residual=[D*int(v) for v in c]
    for i,z in enumerate(y):
        if z:
            l,r=C.indptr[i:i+2]
            for j,h in zip(C.indices[l:r],C.data[l:r]):
                residual[j]-=z*int(h)
    return min(box,sum(map(abs,residual))//D)

def cover(p,q,flip,den=128):
    a,b=data(p,q)
    N=2**(p+q)
    kp,kq=axis(p),axis(q)
    def excludes(lo,hi):
        u,v=(den,lo) if flip else (lo,den)
        c=(den*a+hi*b) if flip else (hi*a+den*b)
        H=int(abs(c).sum()); floor=N*N*max(u*u*kp,v*v*kq)
        old=None
        while H*H>floor:
            lim=(H*H-1)//(N*N)
            cut=tuple(0 if lim<j*v*v else
                      min(p+1,(lim-j*v*v)//(u*u)+1) if u else p+1
                      for j in range(q+1))
            if cut==old:
                return False
            old=cut
            h=bound(p,q,cut,c,False)
            # Subdivide wide intervals before paying for a full dense system.
            if h*h>floor and (h*h-1)//(N*N)==lim and hi-lo<=2:
                h=min(h,bound(p,q,cut,c,True))
            H=min(H,h)
        return True
    left=[]
    def visit(lo,hi):
        if excludes(lo,hi):
            stats['closed intervals']+=1
        elif hi==lo+1:
            if left and left[-1][1]==lo:
                left[-1]=(left[-1][0],hi)
            else:
                left.append((lo,hi))
        else:
            mid=(lo+hi)//2
            visit(lo,mid); visit(mid,hi)
    visit(0,den)
    return left

print("repaired exception axes:",[(n,axis(n)) for n in range(1,40)
      if sum(comb(n,k)*abs(n-2*k) for k in range(n+1))**2>
         4**n*(primes(n+1)[-1]-1)],flush=True)
start=monotonic()
for n in range(25,41):
    unresolved=[]
    for p in range(n//2,0,-1):
        q=n-p
        left=cover(p,q,False)
        right=cover(p,q,True) if p!=q else left
        if left or right:
            unresolved.append((p,q,left,right))
        system.cache_clear()
        if monotonic()-start>252:
            print("partial arity",n,"checked p down to",p,"unresolved",unresolved,
                  dict(stats),flush=True)
            break
    else:
        print("arity",n,"all splits; unresolved",unresolved,dict(stats),flush=True)
        continue
    break
```
