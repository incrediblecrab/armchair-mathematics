```python
from functools import lru_cache
from fractions import Fraction
from math import gcd, isqrt, lcm
import numpy as np

P = 65537

@lru_cache(None)
def comp(t, n=4):
    if n == 1:
        return ((t,),)
    return tuple((i,) + z for i in range(t + 1) for z in comp(t - i, n - 1))

def feasible(k, v, r):
    return all(x or y <= z for x, y, z in zip(k, v, r))

def bump(x, j, s):
    return x[:j] + (x[j] + s,) + x[j+1:]

def stack(r, K, b):
    C = [(k,v) for k in comp(K) for v in comp(b) if feasible(k,v,r)]
    ci = {c:i for i,c in enumerate(C)}
    H, Aout = [], []
    for s in range(1,K+1):
        for h in range(b+1):
            for a in comp(K-s):
                for u in comp(b-h):
                    if feasible(a,u,r):
                        H.append([ci[bump(a,j,s),bump(u,j,h)] for j in range(4)])
                        Aout.append(a)
    return len(C), H, np.asarray(Aout, dtype=np.int64)

def factor(H):
    E, forward = {}, []
    for i,J in enumerate(H):
        z = dict.fromkeys(J,1)
        used, coeff = [], []
        while z:
            c = min(z)
            t = z[c]
            if c not in E:
                it = pow(t,-1,P)
                E[c] = {d:(x*it)%P for d,x in z.items()}
                forward.append((i,c,it,np.array(used,dtype=int),np.array(coeff,dtype=np.int64)))
                break
            used.append(c)
            coeff.append(t)
            for d,x in E[c].items():
                y = (z.get(d,0)-t*x)%P
                if y:
                    z[d] = y
                else:
                    z.pop(d,None)
    upper = []
    for c in sorted(E, reverse=True):
        J = [d for d in E[c] if d != c]
        if J:
            upper.append((c,np.array(J,dtype=int),np.array([E[c][d] for d in J],dtype=np.int64)))
    return E,forward,upper

def backsub(Y,upper):
    for c,J,w in upper:
        Y[c] = (Y[c]-w@Y[J]) % P
    return Y

@lru_cache(None)
def reconstruct(x,M):
    if x == 0:
        return Fraction(0)
    lim = isqrt(M//2)
    a,b,d,e = M,x,0,1
    while b > lim:
        k = a//b
        a,b,d,e = b,a-k*b,e,d-k*e
    if not e or abs(e)>lim or gcd(b,e)!=1 or (b-x*e)%M:
        raise ArithmeticError
    return Fraction(b,e)

def integer_columns(X,M):
    Z = np.empty(X.shape,dtype=object)
    D = []
    for t in range(X.shape[1]):
        v = [reconstruct(int(x),M) for x in X[:,t]]
        d = lcm(*(x.denominator for x in v))
        D.append(d)
        Z[:,t] = [x.numerator*(d//x.denominator) for x in v]
    return Z,np.array(D,dtype=object)

def test(r,K,b):
    n,H,a = stack(r,K,b)
    E,forward,upper = factor(H)
    H = np.array(H,dtype=int)
    def apply(Z):
        return sum(Z[H[:,j]] for j in range(4))
    F = sorted(set(range(n))-E.keys())
    V = np.zeros((n,len(F)),dtype=np.int64)
    V[F,np.arange(len(F))] = 1
    Z,D = integer_columns(backsub(V,upper),P)
    assert not np.any(apply(Z))
    assert np.array_equal(Z[F],np.diag(D))

    # B = m*B_level + sum_j r_j*B_j. Test the five coefficients separately.
    terms = [Z[H[:,j]] for j in range(4)]
    rhs = -np.concatenate([sum(a[:,j,None]*terms[j] for j in range(4))]+terms,axis=1)

    def particular(rhs_mod):
        Y = np.zeros((n,rhs_mod.shape[1]),dtype=np.int64)
        for i,c,it,J,w in forward:
            Y[c] = it*((rhs_mod[i]-w@Y[J])%P)%P
        return backsub(Y,upper)

    M = 1
    X = np.zeros((n,rhs.shape[1]),dtype=object)
    residual = rhs.copy()
    for _ in range(6):
        assert not np.any(residual%M)
        delta = particular(np.asarray((residual//M)%P,dtype=np.int64))
        X += M*delta.astype(object)
        M *= P
        residual = rhs-apply(X)
        if np.any(residual%M):
            i,t = next((int(i),int(t)) for i,t in zip(*np.nonzero(residual%M)))
            print("NONZERO obstruction",r,K,b,"row",i,
                  "coefficient",("m","r0","r1","r2","r3")[t//len(F)],
                  "basis vector",t%len(F),"residual mod",M,int(residual[i,t]%M),flush=True)
            return
        try:
            W,den = integer_columns(X,M)
        except ArithmeticError:
            continue
        if np.array_equal(apply(W),rhs*den):
            print("profile,b,K",r,b,K,"exact rank",len(E),"kernel",len(F),
                  "verified rational lift equations",rhs.shape[1],
                  "max denominator",max(den),"first-order pairing identically zero",flush=True)
            return
    raise ArithmeticError(("exact reconstruction incomplete",r,K,b))

for b in (2,3):
    for profile in ((0,1,b,b),(b,b,b,b)):
        for K in (4,5):
            test(profile,K,b)
```
