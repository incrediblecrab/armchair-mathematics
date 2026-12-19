```python
from itertools import combinations
from functools import lru_cache
from math import prod
import base64, zlib
import numpy as np
from sympy import isprime

ringel = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
H, inf, E = 511, 1 << 8, 4095
C, ybit = E ^ H, 1 << 11
weights = [5,7,11,13,17,19,23,29,1,2,3,1]
P = prod(weights[:8])
def bits(S):
    return sum(1 << i for i in S)

def chi(D, I):
    if len(set(I)) != len(I):
        return 0
    return (-1)**sum(a>b for a,b in combinations(I,2)) * D[tuple(sorted(I))]

def construct(string):
    assert len(string) == 84
    h = dict(zip(combinations(range(9),3), (1 if c=="+" else -1 for c in string)))
    D = {I:(h[I[:3]] if I[-1]==9 else 0) for I in combinations(range(10),4)}
    for e, lex in [(10,[(0,1),(9,1),(1,1),(2,1)]),
                   (11,[(3,1),(9,-1),(4,1),(5,1)])]:
        for I in combinations(range(e),3):
            values = [sg*chi(D,I+(j,)) for j,sg in lex]
            D[I+(e,)] = next((v for v in values if v),0)
    bases = {bits(I) for I,v in D.items() if v}
    assert bases == {bits(I) for I in combinations(range(12),4) if bits(I)&C}
    coc = set()
    for I in combinations(range(12),3):
        v = [chi(D,I+(j,)) for j in range(12)]
        pos,neg = (bits(j for j in range(12) if v[j]==s) for s in (1,-1))
        coc.update(((pos,neg),(neg,pos)))
    F,U = [],[]
    for T in range(E+1):
        if not T & inf:
            continue
        cover, at_infinity = 0, False
        for a,b in coc:
            if a & ~T or b & T:
                continue
            cover |= a|b
            if not (a|b) & inf:
                at_infinity = True
        if cover == E:
            F.append(T)
            if at_infinity:
                U.append(T)
    assert (len(F),len(U)) == (176,112)
    return F,U

def rank(S):
    return min(4,min(3,(S&H).bit_count())+(S&C).bit_count())
flats = sorted((S for S in range(E+1) if all(
    rank(S|1<<j)>rank(S) for j in range(12) if not S>>j&1)),
    key=lambda S:(rank(S),S))
@lru_cache(None)
def char(lo,hi):
    mu, coeff = {}, [0]*(rank(hi)-rank(lo)+1)
    for G in flats:
        if lo & ~G or G & ~hi:
            continue
        mu[G] = 1 if G==lo else -sum(m for A,m in mu.items() if not A & ~G)
        coeff[rank(hi)-rank(G)] += mu[G]
    return coeff
def beta(lo,hi):
    return (-1)**(rank(hi)-rank(lo)-1)*sum(i*c for i,c in enumerate(char(lo,hi)))
W = {S:beta(0,S)*beta(S,E) for S in flats if S not in (0,E)}
print("Nonzero (flat mask, weight):",[(S,w) for S,w in W.items() if w])
print("w(H), w(C), beta(M):",W[H],W[C],beta(0,E))

def lookup(p,t):
    b = weights[:]
    b[-1] = t*pow(6,-1,p)%p
    val = [1]*(E+1)
    for m in range(1,E+1):
        bit = m & -m
        val[m] = val[m^bit]*b[bit.bit_length()-1]%p
    return val
def resonant(p,t):
    val = lookup(p,t)
    return [m for m in range(1,E+1) if not m & inf and val[m]**2%p==1]
p = next(q for q in (1000003,1000033,1000037,65521,65519)
         if isprime(q) and resonant(q,1)==[C] and not resonant(q,31))
val = lookup(p,1)
print("p:",p,"all resonant nonempty finite supports at 1:",resonant(p,1),
      "at 31:",resonant(p,31))

def elim(A,B=None):
    n = len(A)
    X = A.copy() if B is None else np.hstack((A,B))
    r,det = 0,1
    for j in range(n):
        nz = np.flatnonzero(X[r:,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        if i!=r:
            X[[r,i]] = X[[i,r]]
            det = -det
        v = int(X[r,j])
        det = det*v%p
        X[r,j:] = X[r,j:]*pow(v,-1,p)%p
        if B is None:
            X[r+1:,j:] = (X[r+1:,j:]-X[r+1:,j,None]*X[r,j:])%p
        else:
            fac = X[:,j].copy()
            fac[r] = 0
            X[:,j:] = (X[:,j:]-fac[:,None]*X[r,j:])%p
        r += 1
    return r,det if r==n else 0,X[:,n:]

def hess_char(A):
    A = A.copy()
    n = len(A)
    for k in range(n-2):
        nz = np.flatnonzero(A[k+1:,k])
        if not len(nz):
            continue
        i = k+1+int(nz[0])
        if i!=k+1:
            A[[i,k+1]] = A[[k+1,i]]
            A[:,[i,k+1]] = A[:,[k+1,i]]
        f = A[k+2:,k]*pow(int(A[k+1,k]),-1,p)%p
        A[k+2:] = (A[k+2:]-f[:,None]*A[k+1])%p
        A[:,k+1] = (A[:,k+1]+A[:,k+2:]@f)%p
    polys = [np.array([1],dtype=np.int64)]
    for i in range(n):
        q = np.zeros(i+2,dtype=np.int64)
        q[1:] = polys[i]
        q[:-1] -= A[i,i]*polys[i]
        f = 1
        for j in range(i-1,-1,-1):
            f = f*int(A[j+1,j])%p
            if not f:
                break
            q[:j+1] -= (f*int(A[j,i])%p)*polys[j]
        polys.append(q%p)
    return polys[-1]

def trim(q):
    nz = np.flatnonzero(q)
    return q[:int(nz[-1])+1] if len(nz) else np.array([0],dtype=np.int64)
def mul(a,b):
    return trim(np.convolve(a,b)%p)
def evaluate(q,u):
    v = 0
    for a in reversed(q):
        v = (v*u+int(a))%p
    return v

def pencil(T, label):
    T = np.array(T,dtype=np.int64)
    sep = T[:,None]^T
    A = np.array(val,dtype=np.int64)[sep]
    B = A*((sep & ybit)!=0)
    M = (A+30*B)%p
    r,d,G = elim(M,B)
    assert r==len(T) and d and np.array_equal(M@G%p,B)
    z = hess_char(G)
    # det A(1+u) = det A(31) sum_k (-1)^k [z^{n-k}]char(G) (u-30)^k.
    q = np.array([0],dtype=np.int64)
    for k in range(len(T),-1,-1):
        q = mul(q,[-30,1])
        q[0] = (q[0]+(-1)**k*int(z[len(T)-k]))%p
    q = trim(q*d%p)
    for t in (0,1,31,43):
        assert evaluate(q,t-1)==elim((A+(t-1)*B)%p)[1]
    order = int(np.flatnonzero(q)[0])
    nulls = [len(T)-elim((A+(t-1)*B)%p)[0] for t in (1,6,pow(P,-1,p))]
    print(label,"size, det(31), degree, order, leading Taylor coefficient:",
          len(T),d,len(q)-1,order,int(q[order]),"nullities at 1,6,1/P:",nulls)
    return q,order

one = np.array([1],dtype=np.int64)
num,den = one,one
for S,w in W.items():
    if not w:
        continue
    J = E^S if S & inf else S
    a = val[J]**2%p
    fac = [1-a,-2*a,-a] if J & ybit else [1-a]
    for _ in range(w):
        if S & inf:
            num = mul(num,fac)
        else:
            den = mul(den,fac)
print("RHS residue after dividing by (t-1)^21:",int(num[21])*pow(int(den[0]),-1,p)%p)

results = []
for name,string in [("Ringel",ringel),("moment-curve control","+"*84)]:
    F,U = construct(string)
    print(name,"feasible, bounded, unbounded:",len(F),len(F)-len(U),len(U))
    if name=="Ringel":
        packed = np.array(U+sorted(set(F)-set(U)),dtype="<u2").tobytes()
        print("Topes, U then B, zlib/base64 uint16 LE:",base64.b64encode(zlib.compress(packed)).decode())
    f,i = pencil(F,name+" V")
    u,j = pencil(U,name+" U")
    print("order difference, normalized ratio coefficient:",j-i,
          int(u[j])*pow(int(f[i]),-1,p)%p)
    print("Entire pencil cross-product equality over F_p:",
          np.array_equal(mul(u,den),mul(f,num)))
    results.append((f,u))
print("Entire Ringel and control pencils agree componentwise:",
      [np.array_equal(a,b) for a,b in zip(*results)])
```
