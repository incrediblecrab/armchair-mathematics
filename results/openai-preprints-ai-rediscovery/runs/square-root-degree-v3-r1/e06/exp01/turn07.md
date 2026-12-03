```python
from math import comb, isqrt
from collections import Counter
from functools import lru_cache
from time import monotonic
from contextlib import nullcontext
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

# Alphabet-free modular lifts, to search beyond total arity 24.
# Write u=(f+1)/2. A forbidden corner (i,j) implies all translates of
# Delta_x^i Delta_y^j u vanish (triangular change from symmetric Walsh
# polynomials to Newton polynomials, with a downward-closed allowed set).
@lru_cache(None)
def primes(n):
    return tuple(r for r in range(2,n+1)
                 if all(r%d for d in range(2,isqrt(r)+1)))

@lru_cache(None)
def stencil(n,r):
    # Mod r, (E-1)^n is the product of (E^(r^k)-1)^digit_k(n).
    # Record the integer stencil and its cyclotomic factors.
    a=[1]; s=1; steps=[]
    while n:
        n,h=divmod(n,r)
        for _ in range(h):
            a=[v-w for v,w in zip([0]*s+a,a+[0]*s)]
            steps.append(s)
        s*=r
    factors=Counter(d for s in steps for d in range(1,s+1) if s%d==0)
    return tuple(a),factors,len(steps)

@lru_cache(None)
def wal(n,i):
    return tuple(sum((-1)**h*comb(i,h)*comb(n-i,k-h)
                     for h in range(max(0,k-n+i),min(i,k)+1))
                 for k in range(n+1))

@lru_cache(maxsize=4)
def data(p,q):
    wp=np.array([comb(p,l) for l in range(p+1)],dtype=np.int64)
    wq=np.array([comb(q,k) for k in range(q+1)],dtype=np.int64)
    a=np.outer(wp*(p-2*np.arange(p+1)),wq).ravel()
    b=np.outer(wp,wq*(q-2*np.arange(q+1))).ravel()
    W=np.array([np.outer(wal(p,i),wal(q,j)).ravel()
                for j in range(q+1) for i in range(p+1)])
    return a,b,W

@lru_cache(maxsize=24)
def system(p,q,cut):
    _,_,W=data(p,q)
    C=[W[j*(p+1)+i] for j in range(q+1) for i in range(cut[j],p+1)]
    # For each true integer annihilator, keep all translates, but discard
    # annihilators polynomially divisible by another one in both variables.
    generators={}
    def add(ax,ay):
        x,fx,_=ax; y,fy,_=ay
        generators[x,y]=(fx,fy)
    rev=tuple(sum(i<h for h in cut) for i in range(p+1))
    for r in primes(max(p,q)+1):
        for j in range(q+1):
            ay=stencil(j,r)
            for i in range(cut[j],p+1):
                ax=stencil(i,r)
                e=ax[2]+ay[2]
                # Applied to a 0/1 table, this stencil has absolute value
                # at most 2^(e-1). Being 0 mod r, it must vanish exactly.
                if e and 2**(e-1)<r:
                    add(ax,ay)
        for P,Q,first,trans in ((p,q,cut,False),(q,p,rev,True)):
            s=r
            while s<=Q:
                i=first[s]
                # Difference of rows spaced s=r^a has Newton degree < i
                # mod r and entries in {-1,0,1}. If d=i-1<r, it is an
                # ordinary polynomial h over F_r. Either h^3-h has more
                # than 3d roots, or every r-window has sum h^2=0 mod r
                # and sum h=0 mod r. In the latter case h^2, then h,
                # is constant on that window. Overlap gives constancy.
                d=i-1
                rigid=(0<i<=P and r>=3 and
                       (3*d<min(P+1,r) or (P+1>=r and 2*d<r-1)))
                if rigid:
                    x,y=stencil(1,r),stencil(s,r)
                    add(y,x) if trans else add(x,y)
                s*=r
    keep=[]
    for (x,y),(fx,fy) in sorted(generators.items(),
                                key=lambda v:sum(map(len,v[0]))):
        if any(f<=fx and g<=fy for f,g in keep):
            continue
        keep.append((fx,fy))
        u=np.outer(x,y)
        for l in range(p+2-len(x)):
            for k in range(q+2-len(y)):
                v=np.zeros((p+1,q+1),dtype=np.int64)
                v[l:l+len(x),k:k+len(y)]=u
                C.append(v.ravel())
    if not C:
        return None
    C=np.stack(C)
    scale=np.max(abs(C),axis=1)
    E=C/scale[:,None]
    _,R,piv=qr(E.T,mode='economic',pivoting=True)
    keep=piv[:int(np.count_nonzero(abs(np.diag(R))>1.e-8))]
    return C[keep],E[keep],scale[keep]

stats=Counter()
def bound(p,q,cut,c):
    box=int(abs(c).sum())
    sys=system(p,q,cut)
    if sys is None:
        return box
    C,E,scale=sys
    H=int(max(abs(c)))
    opt=linprog(-c/H,A_eq=E,b_eq=np.zeros(len(E)),bounds=(-1,1),method='highs')
    stats['LP']+=1
    if not opt.success:
        return box
    D=2**52
    y=[round(-v*H*D/int(s)) for v,s in zip(opt.eqlin.marginals,scale)]
    # Nothing floating-point is trusted for exclusion.
    residual=c.astype(object)*D
    for z,row in zip(y,C):
        if z:
            residual-=z*row.astype(object)
    return min(box,sum(abs(int(v)) for v in residual)//D)

def cover(p,q,flip,den=128):
    a,b,_=data(p,q)
    N=2**(p+q)
    kp=primes(p+1)[-1]-1
    kq=primes(q+1)[-1]-1
    # A nonconstant symmetric Boolean slice has degree >= largest prime
    # <= n+1 minus one, by the zero-or-full count on each prime window.
    for n,k in [(p,kp),(q,kq)]:
        assert sum(comb(n,l)*abs(n-2*l) for l in range(n+1))**2<=4**n*k
    def excludes(lo,hi):
        u,v=(den,lo) if flip else (lo,den)
        c=(den*a+hi*b) if flip else (hi*a+den*b)
        H=int(abs(c).sum())
        floor=N*N*max(u*u*kp,v*v*kq)
        old=None
        while H*H>floor:
            lim=(H*H-1)//(N*N)
            cut=tuple(0 if lim<j*v*v else
                      min(p+1,(lim-j*v*v)//(u*u)+1) if u else p+1
                      for j in range(q+1))
            if cut==old:
                return False
            old=cut
            H=min(H,bound(p,q,cut,c))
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

try:
    from threadpoolctl import threadpool_limits
    guard=threadpool_limits(limits=1)
except ImportError:
    guard=nullcontext()

start=monotonic()
with guard:
    for n in range(25,41):
        for p in range(n//2,0,-1):
            q=n-p
            left=cover(p,q,False)
            right=cover(p,q,True) if p!=q else left
            print((p,q),"unresolved /128:",left,right,"LPs",stats['LP'],flush=True)
            system.cache_clear()
            if monotonic()-start>252:
                break
        else:
            continue
        break
print(dict(stats),flush=True)
```
