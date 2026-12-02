```python
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm
from sympy import nextprime
import numpy as np

P0 = 65537

@lru_cache(None)
def comp(d,n):
    if n == 1:
        return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

@lru_cache(None)
def canon(w):
    a,b = tuple(sorted(w[:3])),tuple(sorted(w[3:]))
    return (a+b, int(a!=b)) if a<=b else (b+a,-1)

@lru_cache(None)
def reps(a,b):
    S = set()
    for x in comp(a,6):
        for y in comp(b,6):
            w,s = canon(tuple(8*i+j for i,j in zip(x,y)))
            if s: S.add(w)
    return sorted(S)

def piv(A,p):
    R = A.copy()%p
    ids = list(range(len(R)))
    I,J,ds = [],[],[]
    det = 1
    for j in range(R.shape[1]):
        k = len(I)
        hits = np.flatnonzero(R[k:,j])
        if not len(hits): continue
        i = k+int(hits[0])
        if i!=k:
            R[[k,i]] = R[[i,k]]
            ids[k],ids[i] = ids[i],ids[k]
        v = int(R[k,j])
        det = det*v%p
        I.append(ids[k]); J.append(j); ds.append(det)
        h = k+1+np.flatnonzero(R[k+1:,j])
        if len(h):
            mult = R[h,j]*pow(v,-1,p)%p
            R[h,j:] = (R[h,j:]-mult[:,None]*R[k,j:])%p
    return I,J,ds

def pencil(a,b):
    B = reps(a,b)
    ind = {w:i for i,w in enumerate(B)}
    P = 9*np.eye(len(B),dtype=np.int64)
    for i,w in enumerate(B):
        for j,k in combinations(range(6),2):
            z = list(w)
            z[j],z[k] = z[k],z[j]
            u,s = canon(tuple(z))
            if s: P[i,ind[u]] -= s
    assert np.array_equal(P@P,6*P)
    keep = piv(P,P0)[1]
    assert 6*len(keep)==P.trace()
    H = P[:,keep]
    U,V = [],[]
    for dx in range(a+1):
        for dy in range(b+1):
            if dx+dy==0: continue
            for w in reps(a-dx,b-dy):
                r = np.zeros(len(keep),dtype=np.int64)
                t = r.copy()
                for j,e in enumerate(w):
                    z = list(w)
                    z[j] += 8*dx+dy
                    u,s = canon(tuple(z))
                    if s:
                        h = s*H[ind[u]]
                        r += h
                        t += (e//8+e%8)*h
                U.append(r); V.append(t)
    return len(B),keep,np.array(U),np.array(V)

def solve_mod(B,D,p):
    R = np.column_stack((B,D))%p
    n = len(B)
    for j in range(n):
        hits = np.flatnonzero(R[j:,j])
        if not len(hits): return None
        i = j+int(hits[0])
        if i!=j: R[[i,j]] = R[[j,i]]
        R[j,j:] = R[j,j:]*pow(int(R[j,j]),-1,p)%p
        H = np.flatnonzero(R[:,j])
        H = H[H!=j]
        R[H,j:] = (R[H,j:]-R[H,j,None]*R[j,j:])%p
    return R[:,n:]

# Minimal recurrence of v, Tv, ... over F_p. Its reversed coefficients
# give a denominator with constant term 1 for (I-qT)^(-1)v.
def numerator(T,v,p):
    n = len(v)
    hist, echelon = [],[]
    for d in range(n+1):
        z = np.zeros(2*n+1,dtype=np.int64)
        z[:n] = v
        z[n+d] = 1
        for i,u in echelon:
            if z[i]: z = (z-z[i]*u)%p
        nz = np.flatnonzero(z[:n])
        if not len(nz):
            h = z[n:n+d+1][::-1]
            assert h[0]==1
            L = np.zeros((d,d),dtype=np.int64)
            for i in range(d): L[i,i:] = h[:d-i]
            return np.column_stack(hist)@L%p
        i = int(nz[0])
        echelon.append((i,z*pow(int(z[i]),-1,p)%p))
        hist.append(v)
        v = T@v%p
    raise AssertionError("missing Krylov relation")

def residual(U,V,N):
    R,S = U@N,V@N
    return np.column_stack((R[:,0],R[:,1:]+S[:,:-1],S[:,-1]))

# CRT followed by rational reconstruction. Reconstructed arrays are only
# candidates until their polynomial identities are checked over Z.
class CRT:
    def __init__(self):
        self.M = 1
        self.R = None
    def add(self,arrays,p):
        if self.R is None:
            self.R = [a.astype(object) for a in arrays]
        else:
            assert [a.shape for a in arrays]==[r.shape for r in self.R]
            inv = pow(self.M,-1,p)
            for r,a in zip(self.R,arrays):
                r += self.M*(((a-r%p)*inv)%p)
        self.M *= p
    def integers(self):
        M = self.M
        b = isqrt(M//2)
        cache = {}
        out = []
        for r in self.R:
            pairs = []
            den = 1
            for x in r.flat:
                if x not in cache:
                    s,t,c,d = M,int(x),0,1
                    while t>b:
                        k = s//t
                        s,t,c,d = t,s-k*t,d,c-k*d
                    if not d or abs(d)>b or gcd(t,d)!=1 or gcd(d,M)!=1:
                        return None
                    cache[x] = (t,d) if d>0 else (-t,-d)
                u,v = cache[x]
                den = lcm(den,v)
                pairs.append((u,v))
            out.append(np.array([u*(den//v) for u,v in pairs],
                                dtype=object).reshape(r.shape))
        return out

def test(a,b):
    ambient,keep,U,V = pencil(a,b)
    m,n = U.shape
    I,J,d0 = piv(U,P0)
    I1,J1,d1 = piv(U+V,P0)
    F = sorted(set(range(n))-set(J))
    r,k = len(J),len(F)
    print("bidegree",(a,b),"signed dimension",ambient,"projected pencil",U.shape,
          "ranks mod 65537 at 0,1",(r,len(J1)),"pivot determinants",
          (d0[-1],d1[-1]),flush=True)
    B = U[np.ix_(I,J)]
    D = np.column_stack((-U[np.ix_(I,F)],-V[I,:]))
    E,G = U.astype(object),V.astype(object)
    classic,formal = CRT(),CRT()
    classical_done = False
    degrees = None
    witness = None
    p = P0
    for step in range(32):
        if step: p = int(nextprime(max(p,2**22)))
        sol = solve_mod(B,D,p)
        if sol is None: continue
        K = np.zeros((n,k),dtype=np.int64)
        K[J,:] = sol[:,:k]
        K[F,:] = np.eye(k,dtype=np.int64)
        if not classical_done:
            classic.add([K],p)
            candidate = classic.integers()
            if candidate is not None and not np.any(E@candidate[0]):
                Z = candidate[0][F,:]
                assert np.array_equal(Z,Z[0,0]*np.eye(k,dtype=object)) and Z[0,0]
                classical_done = True
                print("exact classical rank/nullity",r,k,
                      "integer kernel free-coordinate scale",Z[0,0],flush=True)
        if len(J1)>r and classical_done:
            print("LOSS: first",r+1,"sample pivots; determinant",d1[r],
                  "rows",I1[:r+1],"columns",J1[:r+1],"basis columns",keep,flush=True)
            return
        if witness is not None:
            if classical_done:
                print("LOSS: bordered pivot minor",witness,flush=True)
                return
            continue
        T = np.zeros((n,n),dtype=np.int64)
        T[J,:] = sol[:,k:]
        Ns = [numerator(T,K[:,j],p) for j in range(k)]
        for j,N in enumerate(Ns):
            W = residual(U,V,N)%p
            hits = np.argwhere(W.T!=0)
            if len(hits):
                d,i = map(int,hits[0])
                # det([B(q),c(q);row(q),entry(q)]) = det(B(q))*residual/h.
                witness = (p,I+[i],J+[F[j]],d,int(W[i,d]),keep)
                break
        if witness is not None:
            if classical_done:
                print("LOSS: prime, minor rows/cols, first power, normalized coefficient, basis",
                      witness,flush=True)
                return
            continue
        deg = [s.shape[1]-1 for s in Ns]
        if degrees is None:
            degrees = deg
            print("modular polynomial numerator degrees",degrees,flush=True)
        if deg!=degrees:
            if all(x>=y for x,y in zip(deg,degrees)):
                degrees,formal = deg,CRT()
            else:
                continue
        formal.add(Ns,p)
        Zs = formal.integers()
        if Zs is None: continue
        if any(np.any(residual(E,G,Z)) for Z in Zs): continue
        scales = [Z[F[j],0] for j,Z in enumerate(Zs)]
        assert all(scales) and np.array_equal(
            np.column_stack([Z[F,0] for Z in Zs]),np.diag(scales))
        print("EXACT equality: classical/formal rank",r,"nullity",k,
              "integer polynomial lift degrees",degrees,"free-coordinate scales",scales,
              "largest abs coefficients",[max(abs(x) for x in Z.flat) for Z in Zs],
              "CRT modulus bits",formal.M.bit_length(),flush=True)
        return
    print("reconstruction incomplete; classical certified:",classical_done,flush=True)

for weight in [(7,1),(4,4)]:
    test(*weight)
```
