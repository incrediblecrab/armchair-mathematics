```python
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, lcm
import numpy as np
from scipy.sparse import csr_matrix

P = 65537

@lru_cache(None)
def comp(t,n):
    if n == 1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comp(t-i,n-1))

def bump(x,j,s):
    return x[:j]+(x[j]+s,)+x[j+1:]

# Coefficient of each divided power is a homogeneous polynomial in v0,v1,v2
# depending on k. Equate polynomial coefficients in u0,u1,u2,h before
# restricting to any particular feasible input or output lattice.
def reduced(K,d):
    ks,gs=comp(K,4),comp(d,3)
    ix={(k,g):i*len(gs)+j for i,k in enumerate(ks) for j,g in enumerate(gs)}
    H=[]
    for s in range(1,K+1):
        for a in comp(K-s,4):
            for l in range(d+1):
                for beta in comp(d-l,3):
                    row=[]
                    for j in (range(3) if l else range(4)):
                        g=bump(beta,j,l) if l else beta
                        row.append((ix[bump(a,j,s),g],comb(g[j],l) if l else 1,j,a[j]))
                    H.append(row)
    data=np.zeros((6,len(H),len(ix)),dtype=np.int64)
    for i,row in enumerate(H):
        for c,x,j,t in row:
            data[0,i,c]=data[j+1,i,c]=x
            data[5,i,c]=t*x
    return data

def elim(A,limit=None):
    U=A.copy()%P
    m,n=U.shape
    rows=list(range(m))
    pc=[]
    for c in range(n if limit is None else limit):
        i=len(pc)
        w=np.flatnonzero(U[i:,c])
        if not len(w): continue
        k=i+int(w[0])
        U[[i,k]]=U[[k,i]]
        rows[i],rows[k]=rows[k],rows[i]
        U[i]=U[i]*pow(int(U[i,c]),-1,P)%P
        v=U[:,c].copy()
        v[i]=0
        U=(U-v[:,None]*U[i])%P
        pc.append(c)
        if len(pc)==m: break
    return U,rows[:len(pc)],pc

def modinv(X):
    n=len(X)
    U,_,cc=elim(np.column_stack((X,np.eye(n,dtype=np.int64))),n)
    assert len(cc)==n
    return U[:,n:]

@lru_cache(None)
def rr(x,M):
    if not x: return Fraction(0)
    a,b,d,e=M,x,0,1
    while b>isqrt(M//2):
        k=a//b
        a,b,d,e=b,a-k*b,e,d-k*e
    if not e or abs(e)>isqrt(M//2) or gcd(b,e)!=1: raise ArithmeticError
    return Fraction(b,e)

def inv_exact(Piv):
    n=len(Piv)
    I=np.eye(n,dtype=np.int64)
    U=modinv(Piv)
    X=np.zeros_like(I)
    modulus=1
    for _ in range(3):
        res=I-Piv@X
        assert not np.any(res%modulus)
        X+=modulus*((U@((res//modulus)%P))%P)
        modulus*=P
        vals,idx=np.unique(X,return_inverse=True)
        try:
            fs=[rr(int(t),modulus) for t in vals]
        except ArithmeticError:
            continue
        D=lcm(*(x.denominator for x in fs))
        z=[int(D*x) for x in fs]
        if max(map(abs,z))*int(np.max(abs(Piv).sum(axis=1)))+D>=2**60: continue
        L=np.array(z,dtype=np.int64)[idx].reshape(X.shape)
        if np.array_equal(Piv@L,D*I): return D,L
    raise ArithmeticError("pivot inverse")

def setup(K,d):
    mats=reduced(K,d)
    A=mats[0]
    _,rows,C=elim(A)
    F=sorted(set(range(A.shape[1]))-set(C))
    D,L=inv_exact(A[rows][:,C])
    E=np.zeros((A.shape[1],len(rows)),dtype=np.int64)
    E[C]=L
    V=-(E@A[rows][:,F])
    V[F,np.arange(len(F))]+=D
    assert not np.any(A@V) and np.array_equal(V[F],D*np.eye(len(F),dtype=np.int64))
    # Integer multiples of the pivot-section lift operators and their full residuals.
    M=-(E@mats[1:,rows,:])
    Q=A@M+D*mats[1:]
    return V,M,Q,D

def intmul(S,X,bits):
    # Apply sparse integer matrix to arbitrary-size integers using signed top digit.
    base=1<<bits
    parts=[]
    while int(np.max(X))>=base or int(np.min(X))< -base:
        parts.append(S@np.asarray(X&(base-1),dtype=np.int64))
        X=X>>bits
    Y=(S@np.asarray(X,dtype=np.int64)).astype(object)
    for part in reversed(parts): Y=(Y<<bits)+part
    return Y

def annihilates(seq,x,piv):
    S=np.column_stack([v[piv] for v in seq])
    target=x[piv]
    inv=modinv(np.asarray(S%P,dtype=np.int64))
    c=np.zeros(len(seq),dtype=object)
    res=target.copy()
    modulus=1
    for _ in range(3*len(seq)+10):
        delta=inv@np.asarray(res%P,dtype=np.int64)%P
        c+=modulus*delta.astype(object)
        diff=res-S@delta
        assert not np.any(diff%P)
        res=diff//P
        modulus*=P
        small=(c+modulus//2)%modulus-modulus//2
        if np.array_equal(S@small,target):
            predicted=np.zeros(x.shape,dtype=object)
            for w,t in zip(seq,small):
                if t: predicted+=w*t
            return np.array_equal(predicted,x)
    return False

def certify(V,M,Q,D,offsets):
    weights=np.array((*offsets,11),dtype=np.int64)
    m=csr_matrix(np.tensordot(weights,M,axes=1))
    q=csr_matrix(np.tensordot(weights,Q,axes=1))
    def bits(S):
        return 60-max(1,int(np.max(abs(S).sum(axis=1)))).bit_length()
    bm,bq=bits(m),bits(q)
    X=V.astype(object)
    piv,basis,seq=[],[],[]
    use_relation=True
    for t in range(m.shape[0]):
        x=X.ravel()
        if use_relation:
            y=np.asarray(x%P,dtype=np.int64)
            for p,v in zip(piv,basis):
                if y[p]: y=(y-y[p]*v)%P
            nz=np.flatnonzero(y)
            if not len(nz):
                if annihilates(seq,x,piv): return t
                use_relation=False  # Cayley-Hamilton is a deterministic fallback.
            else:
                p=int(nz[0])
                piv.append(p)
                basis.append(y*pow(int(y[p]),-1,P)%P)
                seq.append(x)
        assert not np.any(intmul(q,X,bq)),(offsets,t,"nonzero full-stack residual")
        X=intmul(m,X,bm)
    return m.shape[0]

all_r=list(combinations(range(11),4))
# A common residue shift c replaces q by q/(1+c*q) times a unit scalar.
gaps=sorted({tuple(x-r[0] for x in r) for r in all_r})
assert len(gaps)==120
for K,ds in ((4,(0,1,2)),(5,(0,1))):
    spaces=[]
    for d in ds:
        V,M,Q,D=setup(K,d)
        depths=[certify(V,M,Q,D,r) for r in gaps]
        spaces.append(V)
        print("K,d =",K,d,"classical and formal reduced nullity",V.shape[1],
              "certified gap triples",len(depths),"Krylov depths",min(depths),max(depths),
              flush=True)
    for b in (2,3):
        vals=[]
        for i,k in enumerate(comp(K,4)):
            for v in comp(b,4):
                # Smallest feasible set among all increasing four-distinct residues.
                if any(not k[j] and v[j]>j for j in range(4)): continue
                row=[]
                for d,V in zip(ds,spaces):
                    gs=comp(d,3)
                    w=np.array([v[0]**g[0]*v[1]**g[1]*v[2]**g[2] for g in gs])
                    row.extend(w@V[i*len(gs):(i+1)*len(gs)])
                vals.append(row)
        rank=len(elim(np.array(vals,dtype=np.int64))[2])
        assert rank==sum(V.shape[1] for V in spaces)=={4:10,5:4}[K]
        print("K,b =",K,b,"formal lifts independent already on minimum profile:",rank,
              "matching classical upper bound in all",len(all_r),"blocks",flush=True)
print("All 1320 four-distinct residue blocks certified over Q(q).")
```
