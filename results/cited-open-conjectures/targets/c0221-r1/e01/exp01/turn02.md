```python
import numpy as np
from scipy.sparse import csr_matrix

P = 65537

def comps(d, n):
    if n == 1:
        yield (d,)
    else:
        for i in range(d + 1):
            for b in comps(d - i, n - 1):
                yield (i,) + b

def matrices(n):
    r = (0, 1, 3, 6, 10)[:n]
    d = n*(n-1)//2
    C = list(comps(d, n))
    I = {a:i for i,a in enumerate(C)}
    R = [(k,b) for k in (1,2) for b in comps(d-k,n)]
    A = np.zeros((len(R),len(C)), dtype=np.int64)
    B = np.zeros_like(A)
    for i,(k,b) in enumerate(R):
        for j in range(n):
            a = list(b)
            a[j] += k
            c = I[tuple(a)]
            z = r[j] + 11*b[j]
            A[i,c], B[i,c] = 1+z,z
    return C,A,B

def factor(M):
    T = M.copy() % P
    N = len(T)
    perm = np.arange(N)
    for j in range(N):
        s = j + int(np.flatnonzero(T[j:,j])[0])
        if j != s:
            T[[j,s]] = T[[s,j]]
            perm[[j,s]] = perm[[s,j]]
        ix = j+1+np.flatnonzero(T[j+1:,j])
        f = T[ix,j]*pow(int(T[j,j]),-1,P)%P
        T[ix,j+1:] = (T[ix,j+1:]-f[:,None]*T[j,j+1:])%P
        T[ix,j] = f
    L = [(np.flatnonzero(T[j,:j]),) for j in range(N)]
    L = [(ix, T[j,ix]) for j,(ix,) in enumerate(L)]
    U = [(j+1+np.flatnonzero(T[j,j+1:]),) for j in range(N)]
    U = [(ix,T[j,ix],pow(int(T[j,j]),-1,P)) for j,(ix,) in enumerate(U)]
    def solve(rhs):
        x = rhs[perm].copy()
        for j,(ix,coeff) in enumerate(L):
            x[j] = (x[j]-coeff@x[ix])%P
        for j in range(N-1,-1,-1):
            ix,coeff,inv = U[j]
            x[j] = (x[j]-coeff@x[ix])*inv%P
        return x
    return solve

def bm(seq):
    f,g,L,delta,b = [1],[1],0,1,1
    for i in range(len(seq)):
        v = (seq[i]+sum(f[j]*seq[i-j] for j in range(1,L+1)))%P
        if not v:
            delta += 1
            continue
        old = f[:]
        q = v*pow(b,-1,P)%P
        f += [0]*max(0,len(g)+delta-len(f))
        for j,x in enumerate(g):
            f[j+delta] = (f[j+delta]-q*x)%P
        if 2*L <= i:
            L,g,b,delta = i+1-L,old,v,1
        else:
            delta += 1
    return L,f

for n in (4,5):
    C,A,B = matrices(n)
    N = len(C)-1
    solve = factor(A[:N,:N])
    a,b = csr_matrix(A),csr_matrix(B)
    v = np.append(solve(-A[:N,N]),1)
    assert not np.any((a@v)%P)
    print("n",n,"q=1 support",np.count_nonzero(v), "of",N+1,flush=True)
    H = [v]
    for i in range(1,151):
        rhs = -(b@H[-1])%P
        w = np.append(solve(rhs[:N]),0)
        if np.any((a@w-rhs)%P):
            print("obstruction at Taylor order",i,flush=True)
            break
        H.append(w)
    rng = np.random.default_rng(42)
    seq = [int(x) for x in np.asarray(H)@rng.integers(P,size=N+1)%P]
    L,f = bm(seq)
    print("Taylor terms",len(seq),"BM order",L,"denominator",f,flush=True)
    G = np.zeros_like(H)
    for j,x in enumerate(f):
        if j < len(H):
            G[j:] = (G[j:]+x*np.asarray(H[:len(H)-j]))%P
    nz = np.flatnonzero(G.any(axis=1))
    h = int(nz[-1])
    cert = (not (a@G[0]%P).any()
            and all(not ((a@G[i]+b@G[i-1])%P).any() for i in range(1,h+1))
            and not (b@G[h]%P).any())
    print("polynomial degree",h,"exact polynomial kernel verified over F_p[s]:",cert,flush=True)
```
