```python
from itertools import combinations, product
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp

def v(i):
    return np.array([(i >> j) & 1 for j in range(6)], dtype=np.int64)

I = np.arange(6)
h = I[[1, 0, 3, 2, 4, 5]]
g = I[[2, 3, 0, 1, 5, 4]]
per = [I, h, g, h[g]]
a, b, c = map(v, (3, 22, 25))
R, U = b - b[per[3]], a - a[g]
B = sp.Matrix(np.column_stack([v(5), v(10), v(48), a, b, c]))
T = sp.Matrix(np.column_stack([v(5), a, b, c, R, U]))
assert abs((B.inv()*T).det()) == 1 and all(x.is_Integer for x in B.inv()*T)

def ia(M):
    assert all(x.is_Integer for x in M)
    return np.array(M.tolist(), dtype=np.int64)

acts6 = [ia(T.inv()*T.extract(list(map(int, s)), list(range(6)))) for s in per]
H = np.array([[1,1,1,1], [1,1,-1,-1], [1,-1,1,-1], [1,-1,-1,1]])
den = np.array([[1,-6,15,-20,15,-6,1]] + [[1,-2,-1,4,-1,-2,1]]*3).T

# Signed 4-by-4 minors, using only small integer products.
def det4(X):
    a0, a1, a2, a3 = X.transpose(1,2,0)
    def two(a,b,i,j):
        return a[i]*b[j] - a[j]*b[i]
    return sum(s * two(a0,a1,i,j) * two(a2,a3,k,l)
               for s,i,j,k,l in [(1,0,1,2,3),(-1,0,2,1,3),(1,0,3,1,2),
                                  (1,1,2,0,3),(-1,1,3,0,2),(1,2,3,0,1)])

def facets(V):
    ix = np.array(list(combinations(range(len(V)), 5)))
    X = V[ix[:,1:]] - V[ix[:,0,None]]
    A = np.column_stack([(-1)**j * det4(np.delete(X,j,axis=2)) for j in range(5)])
    k = (A * V[ix[:,0]]).sum(axis=1)
    E = A @ V.T - k[:,None]
    pos, neg = E.max(axis=1) <= 0, E.min(axis=1) >= 0
    use = pos ^ neg
    C = np.column_stack([A,k])[use] * np.where(pos[use],1,-1)[:,None]
    C //= np.gcd.reduce(np.abs(C),axis=1)[:,None]
    C = np.unique(C,axis=0)
    assert len(C) and np.all(V @ C[:,:5].T <= C[:,5])
    return C[:,:5], C[:,5]

def points(V,A,k,m):
    # Enumerate four quotient coordinates. Intersect the fifth-coordinate
    # fiber with every primitive facet inequality by exact integer division.
    X = np.array(list(product(*(range(int(m*l),int(m*u)+1)
                     for l,u in zip(V.min(0)[:4],V.max(0)[:4])))), dtype=np.int64)
    rhs = m*k - X @ A[:,:4].T
    az = A[:,4]
    ok = np.all(rhs[:,az==0] >= 0,axis=1)
    lo = -np.min(rhs[:,az<0] // (-az[az<0]),axis=1)
    hi = np.min(rhs[:,az>0] // az[az>0],axis=1)
    ok &= lo <= hi
    X, lo, hi = X[ok], lo[ok], hi[ok]
    n = hi-lo+1
    z = np.arange(n.sum()) + np.repeat(lo-(np.cumsum(n)-n),n)
    return np.column_stack([np.repeat(X,n,axis=0),z])

def mask(bits):
    return sum(1 << int(i) for i in np.flatnonzero(bits))

def face_audit(V,A,k,acts,perm,labels,X):
    full = (1<<len(V))-1
    fm = [mask(col) for col in (V @ A.T == k).T]
    faces = {full}
    for f in fm:
        faces |= {s & f for s in faces}
    qmin = []
    for eq in X @ A.T == k:
        s = full
        for j in np.flatnonzero(eq):
            s &= fm[j]
        qmin.append(s)
    fixed = np.stack([np.all(X @ M.T == X,axis=1) for M in acts],axis=1)
    census = Counter()
    witnesses = []
    for s in sorted(faces, key=lambda x:(x.bit_count(),x)):
        ids = [i for i in range(len(V)) if (s>>i)&1]
        if len(ids)<3:
            continue
        d = V[ids] - V[ids[0]]
        nz = np.flatnonzero(np.any(d,axis=1))
        if not len(nz):
            continue
        row = d[nz[0]]
        j = np.flatnonzero(row)[0]
        if np.all(d*row[j] == d[:,j,None]*row):
            continue
        images = [sum(1<<int(pi[i]) for i in ids) for pi in perm]
        if s != min(images):
            continue
        stab = tuple(j for j in range(4) if images[j]==s)
        census[stab] += 1
        if len(stab)==1:
            continue
        old = next((i for i in ids if all(perm[j][i]==i for j in stab)),None)
        if old is not None:
            w = V[old]
        else:
            w = next((X[i] for i in np.flatnonzero(fixed[:,stab].all(axis=1))
                      if not (qmin[i] & ~s)),None)
        if w is None:
            containing = [j for j,f in enumerate(fm) if not (s & ~f)]
            n = A[containing].sum(axis=0)
            off = int(k[containing].sum())
            div = gcd(int(np.gcd.reduce(np.abs(n))),abs(off)) or 1
            return (tuple(labels[i] for i in ids),stab,int(sp.Matrix(d).rank()),
                    tuple(map(int,n//div)),off//div), census, witnesses
        witnesses.append((s,stab,tuple(map(int,w))))
    return None, census, witnesses

def branch(eps,cap):
    seeds = [("0",v(0)),("a",a),("d",v(5)),("f",v(15)),("b",b),("e",b+eps*a)]
    if cap:
        seeds.append(("c+",b+c))
    P, labels = [], []
    for name,y in seeds:
        for i,s in enumerate(per):
            t = tuple(y[s])
            if t not in P:
                P.append(t)
                labels.append(name+str(i))
    perm = [[P.index(tuple(np.array(y)[s])) for y in P] for s in per]
    W = ia(T.inv()*sp.Matrix(P).T).T
    good, bad = [], []
    for p,q in product((1,3,5),range(-4,5)):
        if gcd(p,abs(q))!=1:
            continue
        D = np.zeros((5,6),dtype=np.int64)
        D[:4,:4] = np.eye(4,dtype=int)
        D[4,4:] = (-q,p)
        S = D.T.copy()
        S[4:,4] = next((r,u) for r,u in product(range(-6,7),repeat=2) if p*u-q*r==1)
        assert np.array_equal(D@S,np.eye(5))
        acts = [D@M@S for M in acts6]
        assert all(np.array_equal(J@D,D@M) for J,M in zip(acts,acts6))
        assert [int(J.trace()) for J in acts]==[5,1,1,1]
        V = W @ D.T
        A,k = facets(V)
        X1 = points(V,A,k,1)
        failure,census,wit = face_audit(V,A,k,acts,perm,labels,X1)
        if failure is not None:
            bad.append((p,q,failure))
            continue
        N = [[1]*4]
        for m in range(1,5):
            X = X1 if m==1 else points(V,A,k,m)
            N.append([int(np.all(X @ J.T == X,axis=1).sum()) for J in acts])
        N = np.array(N)
        phi = np.array([sum(den[j]*N[m-j] for j in range(m+1)) for m in range(5)])
        mult = phi @ H.T
        assert np.all(mult%4==0)
        mult //= 4
        good.append((p,q,N,phi,mult,sum(census.values()),len(wit)))
        if np.min(mult)<0:
            print("NEGATIVE",eps,cap,p,q,"D",D.tolist(),"labels",labels,
                  "V",V.tolist(),"N",N.tolist(),"phi",phi.tolist(),"mult",mult.tolist(),
                  "nontrivial-stabilizer face witnesses (bitmask,stab,point)",wit,flush=True)
    print("BRANCH",eps,cap,"passing",[(x[0],x[1]) for x in good],"rejected",len(bad))
    byfail = {}
    for p,q,f in bad:
        byfail.setdefault(f[:3],[]).append((p,q,f[3:]))
    for key,vals in byfail.items():
        print("reject face (preimage labels,stab,dimension)",key,
              "slopes",[z[:2] for z in vals],"first exposing (normal,max)",vals[0][2])
    if good:
        Z = np.array([x[4][2:] for x in good])
        print("componentwise minima/maxima degrees 2,3,4:",Z.min(0).tolist(),Z.max(0).tolist())
        print("degree-3 (+,-) by slope:",[(x[0],x[1],int(x[4][3,1])) for x in good])
        z = min(good,key=lambda x:(x[4][3,1],abs(x[1])+x[0],x[1]))
        print("closest degree-3 (+,-): slope",z[:2],"N",z[2].tolist(),"phi",z[3].tolist(),
              "mult",z[4].tolist(),"required orbits/nontrivial stabilizer",z[5:])
    print(flush=True)

for eps,cap in [(1,False),(-1,False),(1,True)]:
    branch(eps,cap)
```
