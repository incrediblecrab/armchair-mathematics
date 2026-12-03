```python
from functools import lru_cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

# Work at fixed final size N. Several different doubleton counts can share
# one sign certificate. The unrestricted backward minimum is sharpened on
# h=q, where singleton and doubleton matrices commute; the fallback keeps
# the exact remaining counts. All acceptance tests use integers.
def cover(d, e, minblocks, maxblocks, seconds):
    start = monotonic()
    H = 2*d+2*e
    qs = H,H-1
    S = [(h,b) for h in range(H+1) for b in range(h+1)]
    idx = {s:i for i,s in enumerate(S)}
    K = len(S)
    init = np.zeros(K,dtype=object)
    init[0] = 1

    @lru_cache(None)
    def maps(n,r):
        def terms(h,b,n,r):
            c = h-b
            one = ((h,b-1,b),(h,b+1,c),(h+1,b+1,1),(h+2,b+1,n-h))
            if r==1:
                return one
            v = [(h,b,h),(h+1,b,1),(h+2,b+2,n-b+1),(h+2,b,n-c)]
            for j,k,m in one:
                if m and j<=H:
                    v.extend((l,s,m*z) for l,s,z in terms(j,k,n+1,1))
            return v
        groups = {}
        for i,(h,b) in enumerate(S):
            if h>n or b%2!=n%2:
                continue
            v = {}
            for j,k,m in terms(h,b,n,r):
                if m and j<=H:
                    assert 0<=k<=j and m>0
                    v[j,k] = v.get((j,k),0)+m
            for (j,k),m in v.items():
                groups.setdefault((j-h,k-b),[]).append((i,idx[j,k],m))
        return [(np.array(x),np.array(y),np.array(m,dtype=object))
                for g in groups.values() for x,y,m in [zip(*g)]]

    def forward(n,F,r):
        G=np.zeros(K,dtype=object)
        for x,y,m in maps(n,r):
            G[y]+=m*F[x]
        return G

    def back(n,V,r):
        G=np.zeros_like(V)
        for x,y,m in maps(n,r):
            G[x]+=m[:,None]*V[y]
        return G

    @lru_cache(maxsize=900)
    def sortedstate(a,b,rev):
        if not (a or b):
            return init
        r=(1 if a else 2) if rev else (2 if b else 1)
        return forward(a+2*b-r,sortedstate(a-(r==1),b-(r==2),rev),r)

    def rows(F):
        return [tuple(F[idx[q,b]] for b in range(e,q+1,2)) for q in qs]

    # Numerical roots propose separators only. Alternating signs with
    # prescribed owners, not numerical root counts, certify every result.
    def probes(N,bs):
        bands={}
        for b in {bs[0],bs[-1],bs[len(bs)//2]}:
            a=N-2*b
            for rev in (0,1):
                for z,f in enumerate(rows(sortedstate(a,b,rev))):
                    if not f[0] or not f[-1]:
                        return None
                    roots=np.roots([float(v/max(f)) for v in reversed(f)])
                    if any(abs(u.imag)>1e-7*max(1,abs(u.real)) or u.real>=0 for u in roots):
                        return None
                    for j,x in enumerate(sorted(u.real for u in roots)):
                        l,h=bands.get((z,j),(x,x))
                        bands[z,j]=min(l,x),max(h,x)
        order=sorted(bands,key=lambda i:bands[i][0])
        if order[0][0]!=e or any(i[0]==j[0] or bands[i][1]>=bands[j][0]
                                    for i,j in zip(order,order[1:])):
            return None
        cols=[]
        seen=[0,0]
        for i,j in zip(order,order[1:]):
            seen[i[0]]+=1
            x=bands[i][1]/2+bands[j][0]/2
            p=Fraction(float(x)).limit_denominator(10**5)
            if p>=0:
                return None
            for z,q in enumerate(qs):
                D=(q-e)//2
                cols.append((q,p.numerator,p.denominator,(-1)**(D-seen[z]),D))
        pts=cols[::2]
        if any(x*v>=u*y for (_,x,y,_,_),(_,u,v,_,_) in zip(pts,pts[1:])):
            return None
        V=np.zeros((K,len(cols)),dtype=object)
        for j,(q,x,y,sg,D) in enumerate(cols):
            for b in range(e,q+1,2):
                k=b//2
                V[idx[q,b],j]=sg*x**k*y**(D-k)
        return V

    def unrestricted(N,V):
        # Scale the one- and two-node steps by q+1 and q(q+1);
        # their core row sums then equal L and L^2, L=q(q+1).
        weights=np.array([qs[j%2]+1 for j in range(V.shape[1])],dtype=object)
        doubles=weights*(weights-1)
        layer2=None
        layer1=V
        cores=[]
        for z,q in enumerate(qs):
            I=np.array([idx[q,b] for b in range(q+1)])
            J=np.arange(z,V.shape[1],2)
            b=np.arange(q+1,dtype=object)[:,None]
            def coreD(A,b=b,q=q):
                R=np.zeros_like(A)
                R[1:]+=b[1:]*A[:-1]
                R[:-1]+=(q-b[:-1])*A[1:]
                return R
            cores.append((I,J,coreD,[V[np.ix_(I,J)]],None))
        for s in range(1,N+1):
            n=N-s
            P=back(n,layer1,1)*weights
            G=P if s==1 else np.minimum(P,back(n,layer2,2)*doubles)
            nc=[]
            for z,(I,J,D,old,older) in enumerate(cores):
                q=qs[z]
                # Sorted core words: prepend a singleton if present. For
                # all-doubleton words prepend a doubleton to its predecessor.
                A=[(q+1)*D(C) for C in old]
                if not s%2:
                    C=older[-1]
                    A.append(q*(q+1)*(D(D(C))+q*C))
                if n>=q:
                    G[np.ix_(I,J)]=np.minimum.reduce(A)
                nc.append((I,J,D,A,old))
            cores=nc
            layer2,layer1=layer1,G
        return min(layer1[0])>0

    def countwise(N,bs,V):
        amax=N-2*min(bs)
        bmax=max(bs)
        prev={}
        good=[]
        for a in range(amax+1):
            cur={}
            for b in range(min(bmax,(N-a)//2)+1):
                n=N-a-2*b
                if a==b==0:
                    W=V
                else:
                    P=back(n,prev[b],1) if a else None
                    Q=back(n,cur[b-1],2) if b else None
                    W=Q if P is None else P if Q is None else np.minimum(P,Q)
                cur[b]=W
                if n==0 and b in bs and min(W[0])>0:
                    good.append(b)
            prev=cur
        return set(good)

    t=sp.Symbol("t")
    def small(N,bs):
        def recur(n,F,a,b):
            if a+b:
                if a: recur(n+1,forward(n,F,1),a-1,b)
                if b: recur(n+2,forward(n,F,2),a,b-1)
                return
            fs=[sp.Poly.from_list(f[::-1],t,domain=sp.QQ) for f in rows(F)]
            nz=[f for f in fs if not f.is_zero]
            if not nz: return
            ints=sp.intervals(nz,strict=True)
            roots=[[] for _ in nz]
            for rank,(_,mm) in enumerate(ints):
                for j,m in mm.items(): roots[j].extend([rank]*m)
            assert all(len(rr)==f.degree() for rr,f in zip(roots,nz)),(N,fs)
            if len(nz)==2:
                f,g=(roots[1],roots[0]) if e else roots
                assert len(f)-len(g) in (0,1)
                assert all(x<=y for x,y in zip(f,g)) and all(y<=x for y,x in zip(g,f[1:])),(N,fs)
            total=sum(nz[1:],nz[0])
            assert sum(m*h.count_roots(-sp.oo,sp.oo) for h,m in total.sqf_list()[1])==total.degree()
        for b in bs: recur(0,init,N-2*b,b)

    words=classes=uniform=grouped=0
    failed=[]
    for N in range(2*d+e,2*maxblocks+1,2):
        bs=[b for b in range(N//2+1) if minblocks<=N-b<=maxblocks]
        if not bs: continue
        def visit(bs):
            nonlocal uniform,grouped
            V=probes(N,bs)
            if V is not None:
                if unrestricted(N,V):
                    uniform+=1
                    return set(bs)
                good=countwise(N,bs,V)
                if good: grouped+=1
                if len(good)==len(bs):
                    return good
                left=sorted(set(bs)-good)
            else:
                good=set()
                left=bs
            if len(left)==1:
                if N<=15:
                    small(N,left)
                    return set(bs)
                return good
            j=len(left)//2
            return good|visit(left[:j])|visit(left[j:])
        if N<=15:
            # Through N=15 the independent all-slice Sturm screen is already complete.
            continue
        good=visit(bs)
        words+=sum(comb(N-b,b) for b in good)
        classes+=len(good)
        if set(bs)-good: failed.append((N,sorted(set(bs)-good)))
        if N%10==e or N>=2*maxblocks-2:
            print("d,e,N,conditional and unconditional boxes,classes,unresolved:",
                  d,e,N,grouped,uniform,classes,len(failed),flush=True)
        if monotonic()-start>seconds:
            print("time cutoff at final size",N,flush=True)
            break
    print("RESULT d,e,block interval,last N,new words,count classes,unresolved:",
          d,e,(minblocks,maxblocks),N,words,classes,failed[:12],flush=True)

for args in ((5,1,20,47,85),(6,0,1,45,80),(6,1,1,58,98)):
    cover(*args)
```
