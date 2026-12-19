```python
from pathlib import Path
from itertools import permutations, combinations
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from sympy import Matrix

cache = Path("square55_m11_projection.npz")
if not cache.exists():
    def perm(cycles):
        p = list(range(11))
        for c in cycles:
            for i,j in zip(c,c[1:]+c[:1]):
                p[i-1] = j-1
        return tuple(p)

    gens = [perm([list(range(1,12))]), perm([[3,7,11,8],[4,10,5,6]])]
    W = [tuple(range(11))]
    seen = set(W)
    for w in W:
        for s in gens:
            v = tuple(s[i] for i in w)
            if v not in seen:
                seen.add(v)
                W.append(v)
    norm = {tuple(w.index(i) for i in range(4)):w for w in W}
    assert len(norm)==len(W)==7920
    assert all(tuple((a*x+b)%11 for x in range(11)) in seen
               for a in (1,3,4,5,9) for b in range(11))

    H = np.empty((322560,16),dtype=np.uint8)
    z = 0
    for a,b,c,d in permutations(range(1,16),4):
        if c==a^b or d in (a^b,a^c,b^c,a^b^c):
            continue
        L = [0]
        for v in (a,b,c,d):
            L += [x^v for x in L]
        H[z:z+16] = np.arange(16,dtype=np.uint8)[:,None]^np.array(L,dtype=np.uint8)
        z+=16
    assert z==len(H)

    P = [(0,1,2,3)+p for p in permutations(range(4,11))]
    ix = {p:i for i,p in enumerate(P)}
    transport, ids, reps, sizes = {},[],[],[]
    for j,S in enumerate(((0,1,2,4,8),(0,1,2,3,4))):
        C = tuple(i for i in range(16) if i not in S)
        mask = (1<<H[:,S].astype(np.int32)).sum(axis=1)
        masks,first = np.unique(mask,return_index=True)
        for m,f in zip(masks,first):
            assert int(m) not in transport
            transport[int(m)] = j,tuple(map(int,H[f,list(C)]))
        act = [tuple(C.index(int(h[i])) for i in C)
               for h in H[mask==sum(1<<i for i in S)]]
        ID = [-1]*len(P)
        for start,p in enumerate(P):
            if ID[start]>=0: continue
            orbit = set()
            for a in act:
                v = tuple(p[i] for i in a)
                w = norm[v[:4]]
                orbit.add(ix[tuple(w[x] for x in v)])
            for u in orbit:
                assert ID[u]==-1
                ID[u]=len(reps)
            inv = [None]*16
            for i,v in zip(C,p): inv[i]=v
            for i,v in zip(S,range(11,16)): inv[i]=v
            reps.append(inv)
            qj,rem=divmod(len(orbit)*len(masks)*7920*120,2*55*len(H))
            assert rem==0
            sizes.append(qj)
        ids.append(ID)
    assert len(transport)==4368 and sum(sizes)==589680
    def identify(g):
        j,C = transport[sum(1<<i for i,v in enumerate(g) if v>=11)]
        v = tuple(g[i] for i in C)
        w = norm[v[:4]]
        return ids[j][ix[tuple(w[x] for x in v)]]
    A = np.zeros((len(reps),len(reps)),dtype=np.int64)
    for j,g in enumerate(reps):
        assert identify(g)==j
        for u,v in combinations(range(16),2):
            h=g.copy()
            h[u],h[v]=h[v],h[u]
            A[identify(h),j]+=1
    q=np.array(sizes,dtype=np.int64)
    np.savez_compressed(cache,A=A,q=q,reps=np.array(reps))
data=np.load(cache)
A,q,reps=data["A"],data["q"],data["reps"]
n=len(q)
assert n==88 and (A.sum(axis=0)==120).all() and np.array_equal(A@q,120*q)
assert np.array_equal(A*q,(A*q).T)

# Work over Z/(5^8). Only the prime 5 can obstruct this projection's
# lattice membership, since q/24 is already integral and A(q/24)=5q.
def certificate(p,k):
    m=p**k
    B=A.copy()%m
    U=np.eye(n,dtype=np.int64)
    def val(x):
        if not x: return k
        e=0
        while x%p==0:
            x//=p
            e+=1
        return e
    for r in range(n+1):
        for i in range(r,n):
            d=p**min((val(int(x)) for x in B[i,r:]),default=k)
            residue=int(U[i]@q)%d
            if residue:
                w=U[i]%d
                assert not (w@A%d).any() and int(w@q)%d==residue
                return d,residue,[(j,int(x)) for j,x in enumerate(w) if x]
        if r==n: break
        sub=B[r:,r:]
        nz=np.argwhere(sub!=0)
        if not len(nz): break
        i,j=min(nz,key=lambda ij:val(int(sub[tuple(ij)])))
        i,j=int(i)+r,int(j)+r
        B[[r,i]]=B[[i,r]]
        U[[r,i]]=U[[i,r]]
        B[:,[r,j]]=B[:,[j,r]]
        x=int(B[r,r]); d=p**val(x)
        unit=pow(x//d,-1,m)
        B[r]=B[r]*unit%m
        U[r]=U[r]*unit%m
        assert B[r,r]==d
        f=B[r+1:,r].copy()//d
        B[r+1:]=(B[r+1:]-f[:,None]*B[r])%m
        U[r+1:]=(U[r+1:]-f[:,None]*U[r])%m
    return None

cert=certificate(5,8)
print("5-adic obstruction (modulus, residue, nonzero row weights):",cert,flush=True)
if cert:
    print("Nonzero weights keyed by inverse representative instead of block ID:",
          [(reps[i].tolist(),v) for i,v in cert[2]],flush=True)
else:
    # Find a bounded integer solution to the projected system, not a tiling.
    # An upper bound uses each individual row inequality A[i,j] y[j]<=q[i].
    ub=np.min(np.where(A>0,q[:,None]//np.maximum(A,1),10**9),axis=0)
    res=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),ub),
             constraints=LinearConstraint(A,q,q),options={"time_limit":25})
    print("Projected MILP:",res.message,flush=True)
    if res.x is not None:
        y=np.rint(res.x).astype(np.int64)
        print("Exact feasibility:",bool(np.array_equal(A@y,q) and (y>=0).all()
                                       and (y<=q).all() and y.sum()==4914),
              "y:",y.tolist(),flush=True)
    # Exact rational parameterization. In particular, if some rows have
    # zero nullspace coordinates, their block counts are forced.
    from sympy.polys.matrices import DomainMatrix
    D=DomainMatrix.from_Matrix(Matrix(A.tolist()))
    N=D.nullspace().primitive()[1].to_Matrix()
    print("Rational nullity:",N.rows,flush=True)
    wanted=[i for i in range(n) if q[i]%120]
    print("Nonintegral barycenter blocks; coordinate restrictions on kernel:",
          [(i,int(q[i]),list(N[:,i])) for i in wanted],flush=True)
    fixed=[i for i in range(n) if not any(N[:,i])]
    print("Forced block counts (block, numerator over 120):",
          [(i,int(q[i])) for i in fixed],flush=True)
```
