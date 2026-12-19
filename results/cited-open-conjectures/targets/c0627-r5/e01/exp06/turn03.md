```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

def setup(m):
    P = np.indices((m,)*3,dtype=np.int16).reshape(3,-1).T
    X = np.column_stack(((-P.sum(1))%m,P))
    J = X.sum(1)//m
    def ix(p):
        return ((p[...,0]%m)*m+(p[...,1]%m))*m+(p[...,2]%m)
    diff = ix(P[:,None,:]-P[None,:,:])
    @lru_cache(None)
    def tab(d):
        ok = (X <= m-1-np.array(d)).all(1)
        return tuple(np.where(ok & (J==h))[0] for h in range(4))
    return P, ix, diff, tab

def tetra(m):
    P,ix,diff,tab = setup(m)
    D=2*m-1
    val=np.gcd.reduce(np.column_stack((P,np.full(len(P),m))),axis=1)
    strats=[val==2**i for i in range(m.bit_length()-1)]
    sizes=np.array([s.sum() for s in strats])
    g=[[] for _ in range(D+1)]
    for d in product(range(m), repeat=4):
        if sum(d)<=D:
            g[sum(d)].append(d)
    cs=[[d for d in a if d==tuple(sorted(d))] for a in g]
    cstat=[np.array([[[s[tab(c)[h]].sum() for s in strats] for h in (1,2,3)]
                     for c in G]) for G in cs]
    unresolved=[]
    for sa in range(D+1):
        for a in cs[sa]:
            A=tab(a)
            for sb in range(D-sa+1):
                sc=D-sa-sb
                if not cs[sc]: continue
                for b in g[sb]:
                    if tuple(zip(a,b))!=tuple(sorted(zip(a,b))): continue
                    B=tab(b)
                    U=np.zeros((4,m**3),bool)
                    for h,i in product((1,2,3),range(4)):
                        j=5-h-i
                        if 0<=j<=3:
                            U[h,diff[np.ix_(A[i],B[j])]]=True
                    ns=np.stack([U[1:,s].sum(1) for s in strats],axis=1)
                    for k in np.where((ns+cstat[sc]<=sizes).all(axis=(1,2)))[0]:
                        unresolved.append((a,b,cs[sc][k],U))
    # Enumerate columns of -M instead of M; test every invertible matrix.
    # A partial assignment need only obey probes supported in those columns.
    def surviving_matrix(C,U):
        probes=[(P[x],h) for h in (1,2,3) for x in C[h]]
        bystage=[[] for _ in range(3)]
        for p,h in probes:
            bystage[np.nonzero(p)[0][-1]].append((p,h))
        Ns=[int(u.sum()) for u in U]
        for l in bystage:
            l.sort(key=lambda t:-Ns[t[1]])
        col=P[(P%2!=0).any(1)]
        def grow(cols,rankspan):
            k=len(cols)
            valid=np.ones(len(col),bool)
            for p,h in bystage[k]:
                offset=sum((p[i]*cols[i] for i in range(k)),start=0)
                valid &= ~U[h,ix(offset+p[k]*col)]
                if not valid.any(): return None
            for x in col[valid]:
                u=int(ix_bits(x))
                if u in rankspan: continue
                nc=cols+[x]
                if k==2: return np.stack(nc,axis=1)
                ans=grow(nc,rankspan|{v^u for v in rankspan})
                if ans is not None: return ans
            return None
        def ix_bits(x):
            return ((x[0]&1)<<2)|((x[1]&1)<<1)|(x[2]&1)
        return grow([],{0})
    bad=[]
    for a,b,c,U in unresolved:
        M=surviving_matrix(tab(c),U)
        if M is not None:
            bad.append((a,b,c,(-M%m).tolist()))
    print("tetra",m,"coarse total",10*m-11,"canonical exceptions to cardinality",
          len(unresolved),"with some bad GL matrix",len(bad),"examples",bad[:8],flush=True)

def cubetest(q,ns):
    P=np.indices((q,)*3,dtype=np.int16).reshape(3,-1).T
    x,y,z=P.T
    perm=np.ravel_multi_index((-(x+y)%q,-(y+z)%q,-(z+x)%q),(q,)*3)
    vertices=list(product((0,1),repeat=3))
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    @lru_cache(None)
    def tab(c):
        F=np.zeros((3*q+1,q,q,q),bool)
        F[0,0,0,0]=True
        for v,n in zip(vertices,c):
            h=1
            while n:
                k=min(h,n)
                F[k:] |= np.roll(F[:-k],tuple(k*i for i in v),axis=(1,2,3))
                n-=k;h*=2
        T=F[[q,2*q,3*q]].reshape(3,-1)
        R=np.empty_like(T)
        R[:,perm]=T[::-1]
        return tuple(map(bits,T)),tuple(map(bits,R))
    for n in ns:
        a,b=divmod(n,q-1)
        c=(q-1,)*a+((b,) if b else ())
        caps=sorted(set(permutations(c+(0,)*(8-len(c)))))
        L,R=zip(*(tab(c) for c in caps))
        hist=Counter()
        low=None
        for i,A in enumerate(L):
            for j,B in enumerate(R):
                sz=tuple((a&b).bit_count() for a,b in zip(A,B))
                hist[sum(s>0 for s in sz)]+=1
                if low is None or sum(sz)<low[0]:low=(sum(sz),sz,caps[i],caps[j])
        print("cube extreme",q,n,"all ordered pairs",sum(hist.values()),
              "nonempty splits hist",dict(sorted(hist.items())),"min",low,flush=True)

tetra(4)
cubetest(9,[29,30,31,32,33])
tetra(8)
```
