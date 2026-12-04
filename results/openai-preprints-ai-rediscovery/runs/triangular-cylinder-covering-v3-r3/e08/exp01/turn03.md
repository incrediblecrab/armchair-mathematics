```python
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import lcm, isqrt, gcd
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Quotient the exact chamber LP by independent s,w reflections and
# (x,s,w) -> (-x,w,s). This is only a symmetry reduction of a fractional
# relaxation; its lower bound applies to nonsymmetric integral covers too.
def mesh(n,D):
    ks=range(-D//2,D//2+1)
    ticks=[F(i,n) for i in range(-2*n,2*n+1)]
    dirs=list(product(ks,repeat=2))
    def lines(t):
        return sorted({(F(k,D),b) for k,b in product(ks,ticks)} |
                      {(F(t*j,2),F(j,2)) for j in [-1,1]})
    sl,wl=lines(1),lines(-1)
    events={x for x in ticks if 0<=x<=1}
    for ll in [sl,wl]:
        for (u,p),(v,q) in combinations(ll,2):
            if u!=v:
                z=(p-q)/(v-u)
                if 0<z<1: events.add(z)
    ev=sorted(events)
    # Types 0,1 are S,W; type 2 retains (s-kx,w-lx).
    @lru_cache(None)
    def orbit(d,k,l,i,j):
        def flip(h,e): return h if e==1 else -1-h
        o=set()
        for e,f in product([1,-1],repeat=2):
            if d==2:
                p,q=flip(i,e),flip(j,f)
                o.update([(2,e*k,f*l,p,q),(2,-f*l,-e*k,q,p)])
            else:
                q=flip(j,e)
                o.update([(d,0,0,i,q),(1-d,0,0,-1-i,q)])
        return min(o),len(o)
    cols={}; mult=[]; rows=set()
    def col(*z):
        rep,m=orbit(*z)
        if rep not in cols:
            cols[rep]=len(cols); mult.append(m)
        return cols[rep]
    for x0,x1 in zip(ev,ev[1:]):
        x=(x0+x1)/2
        def strips(ll,h):
            ys=sorted({a*x+b for a,b in ll if 0<=a*x+b<=h})
            return [{k:(n*((p+q)/2-F(k,D)*x))//1 for k in ks}
                    for p,q in zip(ys,ys[1:])]
        ix=(n*x)//1
        for sy,wz in product(strips(sl,(1+x)/2),strips(wl,(1-x)/2)):
            row=[col(0,0,0,ix,wz[0]),col(1,0,0,ix,sy[0])]
            row.extend(col(2,k,l,sy[k],wz[l]) for k,l in dirs)
            rows.add(tuple(sorted(row)))
    # Exact polygon areas. Inside this slope square the projections
    # of the two opposite edges cross (possibly at their endpoints).
    def clip(ps,j,c,t):
        out=[]
        for p,q in zip(ps,ps[1:]+ps[:1]):
            a=t*(p[j]-c); b=t*(q[j]-c)
            if a>=0: out.append(p)
            if a*b<0:
                out.append(tuple((a*v-b*u)/(a-b) for u,v in zip(p,q)))
        return out
    cap=[]
    for d,k,l,i,j in cols:
        k,l=F(k,D),F(l,D)
        if d==0: p=[(-1,-1),(1,0),(-1,1)]
        elif d==1: p=[(1,1),(-1,0),(1,-1)]
        else: p=[(1-k,-l),(k,1+l),(-1-k,-l),(k,-1+l)]
        p=[tuple(map(F,v)) for v in p]
        for t,h in enumerate((i,j)):
            p=clip(clip(p,t,F(h,n),1),t,F(h+1,n),-1)
        a=abs(sum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1])))/2
        assert a>0
        cap.append(a*mult[len(cap)])
    rows=sorted(rows)
    width=2+len(dirs)
    A=csr_matrix((np.ones(len(rows)*width,dtype=np.int32),
                  np.array(rows,dtype=np.int32).ravel(),
                  np.arange(0,(len(rows)+1)*width,width)),
                 shape=(len(rows),len(cols)))
    A.sum_duplicates()
    return rows,cap,A

def modinv_matrix(B,p):
    n=len(B)
    H=np.concatenate([B%p,np.eye(n,dtype=np.int64)],axis=1)
    for i in range(n):
        nz=np.flatnonzero(H[i:,i])
        if not len(nz): return None
        j=i+nz[0]
        if j!=i: H[[i,j]]=H[[j,i]]
        H[i]=H[i]*pow(int(H[i,i]),-1,p)%p
        v=H[:,i].copy(); v[i]=0
        H=(H-v[:,None]*H[i])%p
    return H[:,n:]

def recover(z,m):
    r,s=m,z
    a,b=0,1
    h=isqrt(m//2)
    while s>h:
        q=r//s
        r,s=s,r-q*s
        a,b=b,a-q*b
    if not b or abs(b)>h or gcd(s,b)!=1: return None
    return F(s,b)

def test(n,D):
    rows,cap,A=mesh(n,D)
    den=lcm(*(v.denominator for v in cap))
    C=np.array([int(v*den) for v in cap],dtype=np.int64)
    print("n,D",n,D,"orbit LP",A.shape,"capacity denominator",den,flush=True)
    opt=linprog(np.array(cap,float),A_ub=-A,b_ub=-np.ones(len(rows)),
                bounds=(0,None),method="highs-ds")
    assert opt.success,opt.message
    print("  objective (target 1)",opt.fun,flush=True)
    if abs(opt.fun-1)>1e-7: return
    y=-opt.ineqlin.marginals
    inds=np.flatnonzero(y>1e-10)
    def check(v):
        if any(t is None for t in v) or min(v)<0 or sum(v)!=den: return False
        load=[F(0)]*len(C)
        for t,i in zip(v,inds):
            for j in rows[i]: load[j]+=t
        return all(t<=int(c) for t,c in zip(load,C))
    v=[F(float(den*y[i])).limit_denominator(10**6) for i in inds]
    if check(v):
        print("  EXACT mass 1, support",len(inds),"simple reconstruction",flush=True)
        return
    # Recover the basic dual exactly, without rounding away saturated
    # constraints. Work with unknown chamber masses multiplied by den.
    tight=np.flatnonzero(np.abs(A.T@y-np.array(cap,float))<1e-9)
    E=np.vstack([np.ones(len(inds),dtype=np.int64),
                 A[inds][:,tight].T.toarray().astype(np.int64)])
    rhs=np.r_[den,C[tight]].astype(np.int64)
    _,R,piv=qr(E.T.astype(float),mode='economic',pivoting=True)
    nvar=len(inds)
    assert len(R)>=nvar and abs(R[nvar-1,nvar-1])>1e-9
    B=E[piv[:nvar]]; h=rhs[piv[:nvar]]
    for p in (1009,1013,1019,1021):
        inv=modinv_matrix(B,p)
        if inv is not None: break
    assert inv is not None
    rem=h.copy(); m=1; z=[0]*nvar
    for it in range(1,201):
        digit=(inv@(rem%p))%p
        rem=rem-B@digit
        assert np.all(rem%p==0)
        rem//=p
        z=[u+m*int(v) for u,v in zip(z,digit)]
        m*=p
        if it in (1,2,3,4,6,8,12,16,24,32,48,64,96,128,160,200):
            v=[recover(u,m) for u in z]
            if check(v):
                print("  EXACT mass 1, support",nvar,"lift steps",it,
                      "largest weight denominator bits",
                      max(t.denominator.bit_length() for t in v),flush=True)
                return
    print("  exact reconstruction unresolved",flush=True)

for n,D in [(2,4),(4,4),(6,4),(8,4),(10,4),(4,8)]:
    test(n,D)
```
