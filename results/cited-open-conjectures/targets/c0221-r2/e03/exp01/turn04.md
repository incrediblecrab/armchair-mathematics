```python
from functools import lru_cache
from fractions import Fraction
from math import gcd, isqrt, lcm
import numpy as np
from scipy.sparse import csr_matrix, eye

P = 65537

@lru_cache(None)
def comp(t,n=4):
    if n==1:
        return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comp(t-i,n-1))

def bump(x,j,s):
    return x[:j]+(x[j]+s,)+x[j+1:]

def stack(r,b,K):
    def ok(k,v):
        return all(x or y<=z for x,y,z in zip(k,v,r))
    C=[(k,v) for k in comp(K) for v in comp(b) if ok(k,v)]
    ci={c:i for i,c in enumerate(C)}
    H,B=[],[]
    for s in range(1,K+1):
        for h in range(b+1):
            for a in comp(K-s):
                for u in comp(b-h):
                    if ok(a,u):
                        H.append([ci[bump(a,j,s),bump(u,j,h)] for j in range(4)])
                        B.append([r[j]+11*a[j] for j in range(4)])
    ix=np.asarray(H)
    def mat(data):
        return csr_matrix((np.asarray(data,dtype=np.int64).ravel(),ix.ravel(),
                           np.arange(0,4*len(H)+1,4)),shape=(len(H),len(C)))
    return H,mat(np.ones(ix.shape,dtype=np.int64)),mat(B)

@lru_cache(None)
def rat(x,M):
    if not x:
        return Fraction(0)
    a,b,d,e=M,x,0,1
    lim=isqrt(M//2)
    while b>lim:
        k=a//b
        a,b,d,e=b,a-k*b,e,d-k*e
    if not e or abs(e)>lim or gcd(b,e)!=1:
        raise ArithmeticError
    return Fraction(b,e)

def pivot_inverse(H,A):
    n=A.shape[1]
    E,fw={},[]
    for i,js in enumerate(H):
        z=dict.fromkeys(js,1)
        used,co=[],[]
        while z:
            c=min(z)
            t=z[c]
            if c not in E:
                it=pow(t,-1,P)
                E[c]={d:(x*it)%P for d,x in z.items()}
                fw.append((i,c,it,np.array(used,dtype=int),np.array(co,dtype=np.int64)))
                break
            used.append(c)
            co.append(t)
            for d,x in E[c].items():
                y=(z.get(d,0)-t*x)%P
                if y: z[d]=y
                else: z.pop(d,None)
    up=[]
    for c in sorted(E,reverse=True):
        js=[d for d in E[c] if d!=c]
        if js:
            up.append((c,np.array(js),np.array([E[c][d] for d in js],dtype=np.int64)))
    rank=len(fw)
    rows=[v[0] for v in fw]
    def solve(rhs):
        Y=np.zeros((n,rank),dtype=np.int64)
        for t,(_,c,it,J,w) in enumerate(fw):
            Y[c]=it*((rhs[t]-w@Y[J])%P)%P
        for c,J,w in up:
            Y[c]=(Y[c]-w@Y[J])%P
        return Y
    I=np.eye(rank,dtype=np.int64)
    X=np.zeros((n,rank),dtype=np.int64)
    Ap=A[rows]
    M=1
    for _ in range(3):
        res=I-Ap@X
        assert not np.any(res%M)
        X+=M*solve((res//M)%P)
        M*=P
        vals,idx=np.unique(X,return_inverse=True)
        try:
            fs=[rat(int(t),M) for t in vals]
        except ArithmeticError:
            continue
        D=lcm(*(x.denominator for x in fs))
        num=[int(D*x) for x in fs]
        if max(map(abs,num))*4+D>=2**62:
            continue
        L=csr_matrix(np.array(num,dtype=np.int64)[idx].reshape(X.shape))
        if (Ap@L-D*eye(rank,dtype=np.int64,format='csr')).nnz==0:
            return rows,sorted(set(range(n))-E.keys()),D,L
    raise ArithmeticError("pivot inverse reconstruction")

# Exact sparse multiplication by an integer matrix, in machine-word digits.
def intmul(M,Y):
    norm=max(1,int(np.max(abs(M).sum(axis=1))))
    bits=60-norm.bit_length()
    assert bits>=1
    bound=1<<bits
    parts=[]
    while int(np.max(Y))>=bound or int(np.min(Y))< -bound:
        parts.append(M@np.asarray(Y&(bound-1),dtype=np.int64))
        Y=Y>>bits
    R=(M@np.asarray(Y,dtype=np.int64)).astype(object)
    for part in reversed(parts):
        R=(R<<bits)+part
    return R

def modinv(X):
    n=len(X)
    U=np.concatenate((np.asarray(X%P,dtype=np.int64),np.eye(n,dtype=np.int64)),axis=1)
    for j in range(n):
        k=j+int(np.flatnonzero(U[j:,j])[0])
        U[[j,k]]=U[[k,j]]
        U[j]=U[j]*pow(int(U[j,j]),-1,P)%P
        f=U[:,j].copy()
        f[j]=0
        U=(U-f[:,None]*U[j])%P
    return U[:,n:]

def test(r,b,K):
    H,A,B=stack(r,b,K)
    rows,F,D,L=pivot_inverse(H,A)
    n=A.shape[1]
    V=-(L@A[rows][:,F]).toarray()
    V[F,np.arange(len(F))]+=D
    assert not np.any(A@V) and np.array_equal(V[F],D*np.eye(len(F),dtype=np.int64))
    # M/D solves the pivot equations A T = -B with free coordinates zero.
    assert 4*max(abs(int(x)) for x in L.data)*max(map(int,B.data))*len(rows)<2**62
    M=-(L@B[rows])
    M.eliminate_zeros()
    X=V.astype(object)
    piv,basis,seq=[],[],[]
    while True:
        x=X.ravel()
        y=np.asarray(x%P,dtype=np.int64)
        for p,v in zip(piv,basis):
            if y[p]:
                y=(y-y[p]*v)%P
        nz=np.flatnonzero(y)
        if not len(nz):
            # Recover a monic annihilator for the Krylov sequence; as M is
            # integral its true monic minimal polynomial is integral.
            S=np.column_stack([v[piv] for v in seq])
            target=x[piv]
            inv=modinv(S)
            c=np.zeros(len(seq),dtype=object)
            res=target.copy()
            modulus=1
            for _ in range(4*len(seq)+8):
                delta=inv@np.asarray(res%P,dtype=np.int64)%P
                c+=modulus*delta.astype(object)
                res=(res-S@delta)//P
                modulus*=P
                small=(c+modulus//2)%modulus-modulus//2
                if np.array_equal(S@small,target):
                    assert np.array_equal(sum(v*t for v,t in zip(seq,small) if t),x)
                    print("FORMAL rank certified",r,"b,K",b,K,"rank",len(rows),
                          "nullity",len(F),"pivot inverse denominator",D,
                          "integer Krylov annihilator degree",len(seq),flush=True)
                    return
            raise ArithmeticError("Krylov relation not reconstructed")
        p=int(nz[0])
        piv.append(p)
        basis.append(y*pow(int(y[p]),-1,P)%P)
        seq.append(x)
        Y=intmul(M,X)
        # Full-stack identity, not just the chosen pivot equations.
        assert not np.any(intmul(A,Y)+D*intmul(B,X))
        X=Y
        assert len(seq)<=n

for r in ((0,1,4,9),(3,4,7,9)):
    for b in (2,3):
        for K in (4,5):
            test(r,b,K)
```
