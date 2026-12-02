```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict
from math import gcd, prod
import numpy as np
from sympy import Matrix

P = 65537
triples = list(combinations(range(6), 3))
tabs = [(a,b,s) for a in triples for b in triples if all(i <= j for i,j in zip(a,b))
        for s in range(b[0],6)]
assert len(tabs) == 840

def var(i,j):
    return 1 << (6*j+2*i)

@lru_cache(None)
def minor(a,translated):
    cols = [(a,1)]
    if translated:
        cols += [(a[:i]+(6,)+a[i+1:],-1) for i in range(3)]
    return [(sum(var(i,b[p[i]]) for i in range(3)),
             t*(-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2)))
            for b,t in cols for p in permutations(range(3))]

@lru_cache(None)
def orbit(u):
    v,swaps,ties = u,0,0
    for i in range(3):
        h = 12*i
        a,b = (u>>h)&63,(u>>(h+6))&63
        if a == b:
            ties |= 1<<i
        elif a > b:
            swaps |= 1<<i
            v ^= ((a^b)<<h) | ((a^b)<<(h+6))
    return v,swaps,ties

def add(D,u,t,mask):
    v,swaps,ties = orbit(u)
    if not ties & mask:
        D[v] += -t if (swaps&mask).bit_count()%2 else t

def tableau(tab,mask,translated):
    a,b,s = tab
    D = defaultdict(int)
    for u,h in minor(a,translated):
        for v,k in minor(b,translated):
            w = u+v
            add(D,w+var(0,s),h*k,mask)
            if translated:
                add(D,w+var(0,6),-h*k,mask)
    return {u:t for u,t in D.items() if t}

def source(mask):
    ech,sel = {},[]
    for i,tab in enumerate(tabs):
        D = {u:t%P for u,t in tableau(tab,mask,False).items() if t%P}
        while D:
            u = min(D)
            c = D[u]
            if u not in ech:
                inv = pow(c,-1,P)
                ech[u] = {v:t*inv%P for v,t in D.items()}
                sel.append(i)
                break
            for v,t in ech[u].items():
                a = (D.get(v,0)-c*t)%P
                if a:
                    D[v] = a
                else:
                    D.pop(v,None)
    return sel

lower = [[] for _ in range(64)]
for z in range(64):
    e = tuple((z>>(2*i))&3 for i in range(3))
    if sum(e)>3:
        continue
    for d in product(*(range(v+1) for v in e)):
        k = sum(d)
        if k not in (2,3):
            continue
        code = sum(a<<(2*i) for i,a in enumerate(d))
        f = prod(prod(range(v-a+1,v+1)) for v,a in zip(e,d))
        lower[z].append((code,f,4-sum(e) if k==2 else 0))

def pencil(mask,sel):
    columns,keys = [],set()
    for i in sel:
        H = tableau(tabs[i],mask,True)
        D = defaultdict(lambda:[0,0])
        for u,t in H.items():
            for j in range(7):
                h = 6*j
                for d,f,b in lower[(u>>h)&63]:
                    v,swaps,ties = orbit(u-(d<<h))
                    if ties & mask:
                        continue
                    a = -f*t if (swaps&mask).bit_count()%2 else f*t
                    entry = D[d,v]
                    entry[0] += a
                    entry[1] += b*a
        D = {k:v for k,v in D.items() if any(v)}
        keys.update(D)
        columns.append(D)
    idx = {k:i for i,k in enumerate(sorted(keys))}
    A = np.zeros((len(idx),len(sel)),dtype=np.int64)
    E = np.zeros_like(A)
    for j,D in enumerate(columns):
        for k,(a,b) in D.items():
            A[idx[k],j],E[idx[k],j] = a,b
    return A,E

def profile(M):
    B = np.asarray(M%P,dtype=np.int64)
    ids = np.arange(len(B))
    R,J,det = [],[],1
    for j in range(B.shape[1]):
        k = len(R)
        nz = np.flatnonzero(B[k:,j])
        if not len(nz):
            continue
        i = k+int(nz[0])
        B[[k,i]] = B[[i,k]]
        ids[[k,i]] = ids[[i,k]]
        R.append(int(ids[k]))
        J.append(j)
        p = int(B[k,j])
        det = det*p%P
        f = B[k+1:,j:j+1]*pow(p,-1,P)%P
        B[k+1:,j:] = (B[k+1:,j:]-f*B[k,j:])%P
    return R,J,det

def mm(X,Y):
    bound = X.shape[1]*int(np.abs(X).max())*int(np.abs(Y).max())
    typ = np.int64 if bound < 2**63 else object
    return X.astype(typ,copy=False) @ Y.astype(typ,copy=False)

def ints(D):
    return np.array([[int(x) for x in row] for row in D.to_list()],dtype=object)

def primitive(v):
    g = gcd(*v)
    return v//g if g>1 else v

def insert(v,basis):
    v = primitive(np.asarray(v,dtype=object))
    for p in sorted(basis):
        if v[p]:
            b = basis[p]
            a,d = v[p],b[p]
            g = gcd(a,d)
            v = primitive((d//g)*v-(a//g)*b)
    nz = np.flatnonzero(v)
    if len(nz):
        p = int(nz[0])
        if v[p]<0:
            v = -v
        basis[p] = v
        return v

def moved_rank(M):
    R,J,_ = profile(M)
    if not R:
        assert not np.any(M)
    elif len(J)<M.shape[1]:
        K = ints(Matrix(M[R,:].tolist()).to_DM().nullspace())
        assert K.shape[0] == M.shape[1]-len(J) and not np.any(mm(M,K.T))
    return len(J)

for mask,n,r,det0,det1 in [(1,112,89,48666,20940),(3,92,67,35364,40341)]:
    sel = source(mask)
    assert len(sel)==n
    A,E = pencil(mask,sel)
    R,J,d0 = profile(A)
    S,I,d1 = profile(A+E)
    assert (len(R),d0,len(S),d1)==(r,det0,r,det1)
    print("mask",mask,"pencil",A.shape,"pivot minor residues",d0,d1,flush=True)

    F = sorted(set(range(n))-set(J))
    B = Matrix(A[np.ix_(R,J)].tolist()).to_DM()
    rhs = Matrix(np.column_stack((E[R,:],A[np.ix_(R,F)])).tolist()).to_DM()
    N,h = B.solve_den(rhs,method="rref")
    N,h = ints(N),int(h)
    g = gcd(h,*N.flat)*(1 if h>0 else -1)
    N,h = N//g,h//g
    U = N[:,:n]
    V = np.zeros((n,len(F)),dtype=object)
    V[J,:] = -N[:,n:]
    V[F,:] = h*np.eye(len(F),dtype=object)
    assert not np.any(mm(A,V))
    moved = moved_rank(mm(E,V))
    print("exact classical rank/nullity",r,len(F),"rank E on kernel",moved,
          "common denominator",h,flush=True)

    # hT has rows U on J, and zeros elsewhere. Check E=AT on the
    # smallest T-invariant subspace containing the full classical kernel.
    residual = h*E.astype(object)-mm(A[:,J],U)
    basis,growth = {},[]
    current = V.T
    while True:
        fresh = []
        for v in current:
            b = insert(v,basis)
            if b is not None:
                fresh.append(b)
        if not fresh:
            print("certified formal rank/nullity",r,len(F),"Krylov increments",growth,
                  "closure dimension",len(basis),"all residual entries zero",flush=True)
            break
        growth.append(len(fresh))
        W = np.column_stack(fresh)
        Z = mm(residual,W)
        if np.any(Z):
            i,j = np.argwhere(Z!=0)[0]
            print("nonzero pivot-lift obstruction at layer",len(growth)-1,
                  "row",int(i),"vector",int(j),"value",int(Z[i,j]),flush=True)
            break
        current = np.zeros((n,len(fresh)),dtype=object)
        current[J,:] = mm(U,W)
        current = current.T
```
