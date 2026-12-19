```python
from itertools import combinations, permutations, product
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

# Exact cancellation for arbitrary AG(3,q), not just binary geometry.
x,e = sp.symbols("x e")
f2 = lambda x: x*(x-1)/2
f3 = lambda x: x*(x-1)*(x-2)/6
print("central-line and plane-excess identities:",
      sp.expand(f3(x)+2*f3(x+1)-x*f2(x)),
      sp.expand(f3(x+e)-f3(x)-e*f2(x)-x*f2(e)-f3(e)),
      "outside-line binomials at weights 0,1:",
      [(C2(w),C3(w+1)) for w in (0,1)], flush=True)

P = tuple(range(8))
T,U = frozenset(P[:4]),frozenset(P[4:])
allL = list(map(frozenset,combinations(P,2)))
inside = [l for l in allL if l<=T]
outside = [l for l in allL if not l<=T]
L = inside+outside
def plane(n,p):
    return frozenset(i for i in P if ((i^p)&n).bit_count()%2==0)
planes = [plane(n,p) for n in range(1,8) for p in (0,n&-n)]
H = [T]+[G for l in inside for G in planes if G&T==l]+[U]
assert len(set(H))==14
adj = np.array([[j for j,G in enumerate(H[1:]) if l<=G] for l in outside])
per = [[inside.index(frozenset(pi[x] for x in l)) for l in inside]
       for pi in permutations(range(4))]
op = [(i,j) for i,j in combinations(range(6),2) if not inside[i]&inside[j]]
star = [[i for i,l in enumerate(inside) if p in l] for p in range(4)]
opH = np.array([[(i,j) for i,j in combinations(range(28),2)
                 if L[i]<=G and L[j]<=G and not L[i]&L[j]] for G in H])
hp = np.array([[H.index(plane(n,p)) for n in range(1,8)] for p in P])
lp = np.array([[i for i,l in enumerate(L) if p in l] for p in P])
spH = np.array([[[i for i in lp[p] if L[i]<=H[j]] for j in hp[p]] for p in P])

# [p,E] exact dual cuts. Each retained numerator v has v>=0 and
# Mv<=den, checked over integers. No reliance on vertex completeness.
M = np.array([[(n&d).bit_count()%2==0 for n in range(1,8)]
              for d in range(1,8)],dtype=np.int64)
cuts=set()
for k in range(1,8):
    subs=list(combinations(range(7),k))
    for S in subs:
        for J in subs:
            A=M[np.ix_(J,S)]
            den=abs(round(np.linalg.det(A)))
            if not den: continue
            v=np.zeros(7,dtype=np.int64)
            v[list(S)]=np.rint(np.linalg.solve(A,np.full(k,den))).astype(int)
            if np.any(v<0) or np.any(M@v>den): continue
            d=gcd(den,*map(int,v))
            cuts.add((den//d,*map(int,v//d)))
cuts=np.array(sorted(cuts),dtype=np.int64)
W,den=cuts[:,1:].T,cuts[:,0]
F=L+H
globalA=np.array([[p in G for p in P] for G in F],dtype=np.int64)
globalcuts=[]

def rational(v):
    f=[Fraction(float(x)).limit_denominator(10000) for x in v]
    t=lcm(*(x.denominator for x in f))
    return np.array([int(t*x) for x in f],dtype=np.int64),t

def cover(A,b,total):
    # Floating LP only proposes witnesses. Accept either outcome only
    # after checking a rational primal or separating dual exactly.
    res=linprog(np.ones(A.shape[1]),A_ub=-A,b_ub=-b,bounds=(0,None),method="highs")
    assert res.success
    y,d=rational(res.x)
    if (y>=0).all() and (A@y>=d*b).all() and y.sum()<=d*total:
        y[0]+=d*total-y.sum()
        return True,(y,d)
    u,d=rational(-res.ineqlin.marginals)
    assert (u>=0).all() and (A.T@u<=d).all() and u@b>d*total
    return False,(u,d)

def complete_certificate(c,b,a):
    empty,full=frozenset(),frozenset(P)
    flats=[empty]+[frozenset([p]) for p in P]+F+[full]
    z=dict(zip(flats,[0]*9+list(map(int,c))+list(map(int,b))+[a]))
    cert=[]
    for A in flats:
        for B in flats:
            if not A<B: continue
            mid=[G for G in flats if A<G<B]
            atom=[G for G in mid if not any(J<G for J in mid)]
            pts=sorted(B-A)
            total=z[B]-z[A]
            if not mid: continue  # Put total on the first point.
            if len(mid)==len(atom):
                # Put z[G]-z[A] on the first point of each atom minus A,
                # then put all leftover mass on the first point of B-A.
                if sum(z[G]-z[A] for G in atom)>total: return None
                continue
            A0=np.array([[p in G for p in pts] for G in mid],dtype=np.int64)
            rhs=np.array([z[G]-z[A] for G in mid],dtype=np.int64)
            ok,(y,d)=cover(A0,rhs,total)
            if not ok: return None
            cert.append((sorted(A),sorted(B),list(map(int,y)),d))
    return cert

opts=[(u,v) for u in range(3) for v in range(3-u)]
E=np.array([sum(t,())+(z,) for t in product(opts,repeat=6) for z in range(3)],
           dtype=np.int16)
upper=np.minimum.reduce([E[:,adj[:,j]] for j in range(3)])
sumE=sum(E[:,adj[:,j]] for j in range(3))
ec3=C3(E).sum(1); ecu=(E**3).sum(1)
gc2=C2(E[:,:12]).reshape(-1,6,2).sum(2)
gsq=(E[:,:12]**2).reshape(-1,6,2).sum(2)

for h in (2,3,4,5):
    a=h+2
    st=Counter()
    for c in product(range(h+1),repeat=6):
        if any(tuple(c[i] for i in pi)<c for pi in per): continue
        if any(sum(c[i] for i in s)>h for s in star): continue
        if any(c[i]+c[j]>h for i,j in op): continue
        cc=np.array(c,dtype=np.int16)
        base=np.r_[np.repeat(cc,2),np.int16(0)]
        ids=np.flatnonzero((E<=h-base).all(1))
        B=sumE[ids]+base[adj].sum(1,dtype=np.int16)
        lo=np.maximum(0,(B-a+1)//2); up=upper[ids]
        keep=(lo<=up).all(1)
        ids,B,lo,up=ids[keep],B[keep],lo[keep],up[keep]
        q0=C2(h)-sum(C2(x) for x in c)-gc2[ids]@cc-ec3[ids]
        v0=a**3-h**3-6*sum(x*x for x in c)-3*(gsq[ids]@cc)-ecu[ids]
        dq=B-a-3
        keep=q0+np.where(lo==2,dq,np.where(up==2,np.minimum(0,dq),0)).sum(1)<0
        ids,B,lo,up,q0,v0=ids[keep],B[keep],lo[keep],up[keep],q0[keep],v0[keep]
        keep=v0+np.maximum.reduce([np.where((lo<=x)&(x<=up),
                                    (3*(B-a)-4*x)*x*x,-10000)
                                  for x in (0,1,2)]).sum(1)>0
        ids,B,lo,up,q0,v0=ids[keep],B[keep],lo[keep],up[keep],q0[keep],v0[keep]
        if not len(ids): continue
        rad=up-lo+1
        ends=np.cumsum(rad.prod(1,dtype=np.int64)); starts=np.r_[0,ends[:-1]]
        st['assignments']+=int(ends[-1])
        for begin in range(0,int(ends[-1]),4096):
            n=np.arange(begin,min(begin+4096,ends[-1]))
            ix=np.searchsorted(ends,n,side='right')
            t=n-starts[ix]
            X=np.empty((len(n),22),dtype=np.int16)
            for j in range(22):
                r=rad[ix,j]
                X[:,j]=lo[ix,j]+t%r
                t//=r
            Bx=B[ix]
            q=q0[ix]+((X==2)*(Bx-a-3)).sum(1)
            v=v0[ix]+(((3*(Bx-a)-4*X)*X)*X).sum(1)
            good=(q<0)&(v>0)
            st['Q<0<V']+=int(good.sum())
            if not good.any(): continue
            cv=np.column_stack((np.broadcast_to(cc,(int(good.sum()),6)),X[good]))
            bv=np.column_stack((np.full(int(good.sum()),h),base+E[ids[ix[good]]]))
            q,v=q[good],v[good]
            good=(cv[:,opH[:,:,0]]+cv[:,opH[:,:,1]]<=bv[:,:,None]).all((1,2))
            cv,bv,q,v=cv[good],bv[good],q[good],v[good]
            for p in P:
                if not len(cv): break
                u=bv[:,hp[p]]-cv[:,spH[p]].sum(2)
                R=a-cv[:,lp[p]].sum(1)
                good=(u>=0).all(1)&(R>=0)&(u@W<=R[:,None]*den).all(1)
                cv,bv,q,v=cv[good],bv[good],q[good],v[good]
            st['pass_local_cuts']+=len(cv)
            for cl,bl,Q,V in zip(cv,bv,q,v):
                weights=np.r_[cl,bl]
                if any(w@weights>d*a for w,d in globalcuts): continue
                ok,wit=cover(globalA,weights,a)
                if not ok:
                    globalcuts.append(wit)
                    continue
                st['pass_global']+=1
                cert=complete_certificate(cl,bl,a)
                if cert is not None:
                    print("COUNTEREXAMPLE a,Q,V:",a,int(Q),int(V),
                          "weighted lines:",[(sorted(G),int(w)) for G,w in zip(L,cl) if w],
                          "weighted planes:",[(sorted(G),int(w)) for G,w in zip(H,bl) if w],
                          "nontrivial interval masses (A,B,numerators,denominator):",cert,
                          flush=True)
                    raise SystemExit
    assert st['assignments']=={2:14664,3:129008,4:277560,5:719650}[h]
    print("h,a",h,a,dict(st),"cached exact global separators",len(globalcuts),flush=True)
```
