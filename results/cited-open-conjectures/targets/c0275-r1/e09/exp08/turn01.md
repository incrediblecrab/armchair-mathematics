```python
from itertools import combinations
from collections import Counter
from math import comb, prod
import numpy as np
from scipy.sparse import csr_matrix
from sympy import nextprime

labels = "ABCDEFXYZxyz"
points = [(0,0,1), (1,0,1), (3,0,1), (0,1,1), (2,1,1), (7,1,1),
          (2,1,3), (21,3,10), (19,2,7)]
parent = [*range(9), 6, 7, 8]
U = (1 << 12) - 1
pc = int.bit_count

def subs(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a-1) & s

def mask(I):
    return sum(1 << i for i in I)

def alt(T, I):
    if len(set(I)) != len(I):
        return 0
    inv = sum(a > b for j,a in enumerate(I) for b in I[j+1:])
    return (-1)**inv * T[tuple(sorted(I))]

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def gp(T,n,r):
    tails = np.array([[alt(T, I+(e,)) for e in range(n)]
                      for I in combinations(range(n),r-1)], dtype=np.int8)
    checks = 0
    for J in combinations(range(n),r+1):
        a = [(-1)**j*T[J[:j]+J[j+1:]] for j in range(r+1)]
        v = tails[:,J]*a
        assert np.all((v.min(axis=1)<0) == (v.max(axis=1)>0)), ("GP",J)
        checks += len(v)
    return tails, checks

def factors(T):
    bases = [mask(I) for I,s in T.items() if s]
    rk = [max(pc(a & b) for b in bases) for a in range(U+1)]
    exps, details = Counter(), []
    for K in range(U):
        if any(rk[K | (1<<i)] == rk[K] for i in range(12) if not K>>i & 1):
            continue
        if any(rk[K ^ (1<<i)] < rk[K] for i in range(12) if K>>i & 1):
            continue
        s = 3-rk[K]
        beta = (-1)**(s-1)*sum((-1)**pc(a)*(3-rk[K|a]) for a in subs(U^K))
        mu = sum((-1)**(rk[K]-pc(a)) for a in subs(K) if rk[a]==pc(a))
        if beta*mu:
            exps[12-pc(K)] += beta*mu
            details.append(("".join(labels[i] for i in range(12) if K>>i & 1)
                            or "empty", beta, mu))
    return dict(sorted(exps.items())), details

def build(resolved):
    T9 = {}
    for I in combinations(range(9),3):
        v = det3(*(points[i] for i in I))
        T9[I] = (v>0)-(v<0)
    assert T9[6,7,8] == 0
    T9[6,7,8] = int(resolved)
    T = {I: alt(T9,tuple(parent[i] for i in I)) for I in combinations(range(12),3)}
    _, c3 = gp(T,12,3)
    exp, details = factors(T)

    # Last label is g. In a finite quadruple, dual positive lex extension
    # takes the first nonzero cofactor, with the indicated alternating sign.
    L = {}
    for I in combinations(range(13),4):
        if I[-1] == 12:
            L[I] = T[I[:3]]
        else:
            L[I] = next(((-1)**j*T[I[:j]+I[j+1:]] for j in range(4)
                         if T[I[:j]+I[j+1:]]), 0)
    tails, c4 = gp(L,13,4)
    bases = [mask(I) for I,s in L.items() if s]
    assert all(any(mask(J)&b == mask(J) for b in bases)
               for J in combinations(range(13),2))

    vertices, infinity = set(), set()
    for row in tails:
        if not row.any():
            continue
        if row[12] < 0:
            row = -row
        p = mask(i for i in range(12) if row[i]>0)
        m = mask(i for i in range(12) if row[i]<0)
        if row[12]:
            z = U^(p|m)
            assert pc(z)==3 and any(z&b == z for b in bases)
            vertices.add((p,z))
        else:
            infinity.update(((p,m),(m,p)))
    faces = {(p|a,zz) for p,z in vertices for zz in subs(z) for a in subs(z^zz)}
    topes = sorted(p for p,z in faces if not z)
    B = [p for p in topes if not any((a & ~p)==0 and (b & p)==0 for a,b in infinity)]
    idx = {p:i for i,p in enumerate(B)}
    n = len(B)
    counts = np.zeros((4,n,n), dtype=np.int32)
    for p,z in faces:
        ids = [idx[p|a] for a in subs(z) if (p|a) in idx]
        if ids:
            counts[3-pc(z)][np.ix_(ids,ids)] += 1
    D = np.array([[pc(a^b) for b in B] for a in B])
    A = np.zeros((7,n,n), dtype=np.int32)
    for h,C in enumerate(counts):
        assert not np.any(C[D>3-h])
        for d in range(4-h):
            v = C*(D==d)*(-1)**d
            for j in range(h+1):
                A[d+2*j] += (-1)**(h-j)*comb(h,j)*v
    assert np.array_equal(A[0],np.eye(n,dtype=int))
    print("resolved",resolved,"GP",c3,c4,"finite vertices",len(vertices),
          "infinity cocircuits",len(infinity),"feasible f-vector",
          sorted(Counter(3-pc(z) for p,z in faces).items()),
          "bounded topes",n,flush=True)
    print("flat: (beta, dual mu)",details,"grouped",exp,flush=True)
    return A,exp

def local_det(A):
    # Samuelson–Berkowitz on trailing principal blocks; all operations
    # are additions/multiplications in F_13[u]/u^20, including at singular nodes.
    n = A.shape[1]
    H = [sum(comb(k,j)*2**(k-j)*A[k] for k in range(j,7))%13 for j in range(7)]
    sparse = [csr_matrix(h) for h in H]
    old = np.zeros((1,20),dtype=np.int32)
    old[0,0] = 1
    for off in reversed(range(n)):
        m = n-off
        S = np.zeros((m+1,20),dtype=np.int32)
        S[0,0] = 1
        X = np.zeros((m,20),dtype=np.int32)
        mats = [h[off:,off:] for h in sparse]
        for j,h in enumerate(H):
            S[1,j] = -h[off,off]
            X[1:,j] = h[off+1:,off]
        for i in range(2,m+1):
            Y = mats[0] @ X
            for j in range(1,7):
                Y[:,j:] += mats[j] @ X[:,:20-j]
            Y %= 13
            S[i] = -Y[0]
            Y[0] = 0
            X = Y
        S %= 13
        new = np.zeros_like(S)
        for i in range(20):
            for j in range(20-i):
                new[:,i+j] += np.convolve(S[:,i],old[:,j])[:m+1]
        old = new%13
    return ((-1)**n*old[-1])%13

def local_rhs(exp):
    v = np.zeros(20,dtype=np.int64)
    v[0] = 1
    for k,e in exp.items():
        w = [sum(comb(2*i,j)*2**(2*i-j) for i in range(k) if 2*i>=j)%13
             for j in range(20)]
        for _ in range(e):
            v = np.convolve(v,w)[:20]%13
    return v

def elimination_plan(A):
    nz = np.any(A!=0,axis=0)
    adj = {v:set(map(int,np.flatnonzero(nz[v])))-{v} for v in range(len(nz))}
    plan = []
    while adj:
        v = min(adj,key=lambda w:(len(adj[w]),w))
        ns = adj.pop(v)
        nb = np.array(sorted(ns),dtype=int)
        i,j = np.triu_indices(len(nb))
        plan.append((v,np.minimum(v,nb),np.maximum(v,nb),nb[i],nb[j],i,j))
        for w in ns:
            adj[w].discard(v)
            adj[w].update(ns-{w})
    return plan

def pivoted(A,q,p):
    a = np.zeros(A.shape[1:],dtype=np.int64)
    for c in reversed(A):
        a = (a*q+c)%p
    d = 1
    for k in range(len(a)):
        if not a[k,k]:
            js = np.flatnonzero(a[k+1:,k])
            if not len(js):
                return 0
            j = int(js[0])+k+1
            a[[k,j]] = a[[j,k]]
            d = -d
        s = int(a[k,k])
        d = d*s%p
        col = a[k+1:,k]*pow(s,-1,p)%p
        a[k+1:,k+1:] = (a[k+1:,k+1:]-col[:,None]*a[k,k+1:])%p
    return d

def check_nodes(A,exp,qs,p,plan):
    n = A.shape[1]
    ii,jj = np.nonzero(np.triu(np.any(A!=0,axis=0)))
    w = np.zeros((len(ii),len(qs)),dtype=np.int64)
    for c in reversed(A):
        w = (w*qs+c[ii,jj,None])%p
    a = np.zeros((n,n,len(qs)),dtype=np.int64)
    a[ii,jj] = w
    det = np.ones(len(qs),dtype=np.int64)
    fallback = np.zeros(len(qs),dtype=bool)
    for v,lo,hi,x,y,i,j in plan:
        s = a[v,v]
        det = det*s%p
        if len(lo):
            fallback |= s==0
            inv = np.array([pow(int(h),-1,p) if h else 0 for h in s],dtype=np.int64)
            col = a[lo,hi]
            scale = col*inv%p
            a[x,y] = (a[x,y]-scale[i]*col[j])%p
    for k in np.flatnonzero(fallback):
        det[k] = pivoted(A,int(qs[k]),p)
    rhs = np.ones_like(qs)
    t = qs*qs%p
    for m,e in exp.items():
        v = np.zeros_like(qs)
        for _ in range(m):
            v = (v*t+1)%p
        for _ in range(e):
            rhs = rhs*v%p
    bad = np.flatnonzero(det!=rhs)
    if len(bad):
        k = int(bad[0])
        print("NODE MISMATCH q,p,computed,product,independent pivoted:",
              int(qs[k]),p,int(det[k]),int(rhs[k]),pivoted(A,int(qs[k]),p),flush=True)
    return not len(bad)

def certify(A,exp):
    degree = max(3*A.shape[1],sum((k-1)*e for k,e in exp.items()))
    qs = np.arange(degree+1,dtype=np.int64)
    # Leibniz and the coefficient l1 norm bound every coefficient of
    # the difference. Evenness follows by conjugation by (-1)^#positive.
    bound = prod(map(int,np.abs(A).sum(axis=(0,2))))+prod(k**e for k,e in exp.items())
    plan = elimination_plan(A)
    modulus, p, primes = 1, 10**9, []
    while modulus <= bound:
        p = int(nextprime(p))
        assert p>degree**2 and p*p < 2**63
        if not check_nodes(A,exp,qs,p,plan):
            return
        primes.append(p)
        modulus *= p
        if len(primes)%8==0:
            print("full polynomial: primes passed",len(primes),flush=True)
    print("FULL INTEGER IDENTITY CERTIFIED; square nodes q=0..",degree,
          "prime count",len(primes),"first/last prime",(primes[0],primes[-1]),
          "modulus bits",modulus.bit_length(),"difference bound bits",bound.bit_length(),
          flush=True)

for resolved in (False,True):
    A,exp = build(resolved)
    target = ({12:13,10:12,9:2,8:15} if resolved else {12:12,10:9,9:2,8:12,6:7})
    assert exp==target
    got,want = local_det(A),local_rhs(exp)
    print("local coefficients 0..19, matrix:",got.tolist()," RHS:",want.tolist(),
          "match:",np.array_equal(got,want),flush=True)
    if not np.array_equal(got,want):
        break
    if resolved:
        certify(A,exp)
```
