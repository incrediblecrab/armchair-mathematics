```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import or_
from random import Random
import numpy as np
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

# Non-Pappus, with two more elements parallel to A, followed by a generic
# affine lifting. Bit order: ABCDEFXYZab; a=+A, b=-A. Infinity is g.
names = "ABCDEFXYZab"
n = len(names)
g = n
I = (1 << n) - 1
E = (1 << (n + 1)) - 1
coords = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
          (2,1,3),(21,3,10),(19,2,7)]
def pm(k):
    return -1 if k % 2 else 1
def mask(B):
    return sum(1 << i for i in B)
def subs(s):
    a = s
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & s

@lru_cache(None)
def chiN(B):
    ix = tuple(i if i < 9 else 0 for i in B)
    if len(set(ix)) < 3:
        return 0
    if set(ix) == {6,7,8}:
        v = pm(sum(ix[i] > ix[j] for i,j in combinations(range(3),2)))
    else:
        (a,b,c),(d,e,f),(h,j,k) = (coords[i] for i in ix)
        z = a*(e*k-f*j)-b*(d*k-f*h)+c*(d*j-e*h)
        v = (z > 0) - (z < 0)
    return pm(B.count(10)) * v

@lru_cache(None)
def chi(B):
    if len(set(B)) != 4:
        return 0
    # Expanding along a formal height row with lexicographically dominant
    # positive heights, keeping column g equal to the height unit vector.
    for i in ([B.index(g)] if g in B else sorted(range(4),key=B.__getitem__)):
        v = chiN(B[:i]+B[i+1:])
        if v:
            return pm(i)*v
    return 0

def check_gp(ch,r,m):
    total = 0
    for A in combinations(range(m),r-1):
        for B in combinations(range(m),r+1):
            signs = {pm(j)*ch(A+(x,))*ch(B[:j]+B[j+1:]) for j,x in enumerate(B)}
            assert (1 in signs) == (-1 in signs), (A,B,signs)
            total += 1
    return total

print("Grassmann-Pluecker sign checks (central, lifted):",
      check_gp(chiN,3,n), check_gp(chi,4,n+1))
bases = [mask(B) for B in combinations(range(n),3) if chiN(B)]
rk = [max((s & b).bit_count() for b in bases) for s in range(I+1)]
cc = set()
for B in combinations(range(n+1),3):
    v = [chi(B+(j,)) for j in range(n+1)]
    s = mask(j for j in range(n+1) if v[j])
    m = mask(j for j in range(n+1) if v[j] < 0)
    if s:
        cc.update(((s,m),(s,s^m)))
inf = [(s,m) for s,m in cc if not (s >> g)]
assert all((E^s).bit_count() == 3 for s,m in cc if s >> g)
def agrees(s,m,x):
    return not ((m^x)&s)
def support(C,x):
    return reduce(or_, (s for s,m in C if agrees(s,m,x)), 0)
def faces(C,x,ground):
    union = {0}
    for s,m in C:
        if agrees(s,m,x):
            union |= {a|s for a in union}
    return tuple(ground^a for a in union if a)
F = [x for x in range(I+1) if support(cc,x) == E]
U = [x for x in F if support(inf,x)]
Bnd = sorted(set(F)-set(U))
print("feasible, unbounded, bounded; normal crossing:",len(F),len(U),len(Bnd),True)

prime = 1000003
rng = Random(683914)
baseweights = [rng.randrange(2,prime-1) for _ in range(n)]
def elim(A, inverse=False):
    a = A.copy() % prime
    m,ncols = a.shape
    if inverse:
        assert m == ncols
        a = np.column_stack((a,np.eye(m,dtype=np.int64)))
    rank,det = 0,1
    for j in range(ncols):
        nz = np.flatnonzero(a[rank:,j])
        if not len(nz):
            continue
        i = rank + int(nz[0])
        if i != rank:
            a[[i,rank]] = a[[rank,i]]
            det = -det
        pivot = int(a[rank,j])
        det = det*pivot % prime
        a[rank] = a[rank]*pow(pivot,-1,prime) % prime
        col = a[:,j].copy()
        col[rank] = 0
        a = (a - col[:,None]*a[rank]) % prime
        rank += 1
        if rank == m:
            break
    if inverse:
        assert rank == m, "singular interpolation or Schur pivot"
        return a[:,ncols:]
    return rank, (det % prime if rank == m == ncols else 0)

degree = 0
rhs2 = 1
euler_checks = 0
for K in range(I):
    J = I ^ K
    if any(rk[K | (1<<i)] == rk[K] for i in range(n) if J>>i&1):
        continue
    if any(rk[K ^ (1<<i)] < rk[K] for i in range(n) if K>>i&1):
        continue
    d = 3-rk[K]
    eta = pm(d-1)
    beta = eta*sum(pm(a.bit_count())*(3-rk[K|a]) for a in subs(J))
    mu = sum(pm(rk[K]+a.bit_count()) for a in subs(K) if rk[a]==a.bit_count())
    lam = beta*mu
    degree += (J.bit_count()-1)*lam
    rhs2 *= ((4**J.bit_count()-1)//3)**lam
    if not lam or J.bit_count() == 1:
        continue
    e = J & -J
    O = [(s,m) for s,m in inf if not s&K]
    T = sorted(t for t in subs(J) if support(O,t)==J)
    ti = {x:i for i,x in enumerate(T)}
    positive = [p for p in T if not p&e]
    P = [p for p in positive if not any(not s&e and agrees(s,m,p) for s,m in O)]
    A = sorted({x&K for x in F})
    ai = {x:i for i,x in enumerate(A)}
    AU = [x for x in A if any(s&K and agrees(s&K,m&K,x) for s,m in inf)]
    AB = sorted(set(A)-set(AU))
    assert (len(P),len(AB)) == (beta,mu)
    face = {p:faces(O,p,J) for p in T}
    def sign(L):
        return pm(d-1-(rk[K|L]-rk[K]))
    # Integer coefficient checks BEFORE taking residues: h_p V at x is
    # this signed Euler sum times the single separation monomial b_(p xor x).
    for p in T:
        for x in T:
            c = sum(sign(L) for L in face[p] if not (p^x)&L)
            assert c == int(x==p)+eta*int(x==(p^J))
            euler_checks += 1
    label = ''.join(names[i] for i in range(n) if K>>i&1) or "empty"
    for sigma in (1,-1):
        weights = baseweights.copy()
        prod = 1
        for i in range(n):
            if (J^e)>>i&1:
                prod = prod*weights[i] % prime
        weights[e.bit_length()-1] = sigma*pow(prod,-1,prime) % prime
        mon = np.ones(I+1,dtype=np.int64)
        for z in range(1,I+1):
            b = z & -z
            mon[z] = int(mon[z^b])*weights[b.bit_length()-1] % prime
        assert int(mon[J]) == sigma % prime
        def V(X,Y):
            return mon[np.bitwise_xor.outer(np.asarray(X,dtype=np.int64),
                                             np.asarray(Y,dtype=np.int64))]
        cache = {}
        def local(L):
            if L not in cache:
                T0 = sorted({t&L for t in T})
                cache[L] = (T0,{x:i for i,x in enumerate(T0)},elim(V(T0,T0),True))
            return cache[L]
        def h(p):
            row = np.zeros(len(T),dtype=np.int64)
            for L in face[p]:
                _,li,inv = local(L)
                for t in T:
                    if not (p^t)&(J^L):
                        row[ti[t]] += sign(L)*inv[li[p&L],li[t&L]]
            return row % prime
        H = np.array([h(p)-eta*sigma*h(p^J) for p in P]) % prime
        assert not np.any(H @ V(T,T) % prime)
        # Compare the claimed central pivot minor directly to the positive-
        # half inverse, rather than choosing columns by numerical pivoting.
        ip = [positive.index(p) for p in P]
        pivot = elim(V(positive,positive),True)[np.ix_(ip,ip)]
        assert np.array_equal(H[:,[ti[p] for p in P]],pivot)
        alpha = np.zeros((mu,len(A)),dtype=np.int64)
        alpha[np.arange(mu),[ai[y] for y in AB]] = 1
        if AU:
            alpha[:,[ai[y] for y in AU]] = -V(AB,AU) @ elim(V(AU,AU),True) % prime
        lifted = np.zeros((lam,len(U)),dtype=np.int64)
        for j,x in enumerate(U):
            if x&J in ti:
                lifted[:,j] = np.outer(H[:,ti[x&J]],alpha[:,ai[x&K]]).ravel() % prime
        cols = [U.index(p|y) for p in P for y in AB]
        assert np.array_equal(lifted[:,cols],np.kron(pivot,np.eye(mu,dtype=np.int64)))
        mr,minor = elim(lifted[:,cols])
        assert mr == lam
        vu = V(U,U)
        assert not np.any(lifted @ vu % prime)
        off = 0
        for x in U:
            if x&K not in AB or x&J in ti:
                continue
            L = J ^ support(O,x)
            assert L != J
            T0,li,inv = local(L)
            assert x&L not in li
            fiber = [(x&(J^L))|v for v in T0]
            assert all(t in ti for t in fiber)
            c = inv @ V(T0,[x&L]) % prime
            assert np.array_equal(V(T,fiber) @ c % prime,V(T,[x&J]))
            off += 1
        print("K, sigma, d, beta, mu*, full/unbounded nullity, pivot det mod p, off-tope interpolations:",
              label,sigma,d,beta,mu,len(F)-elim(V(F,F))[0],len(U)-elim(vu)[0],minor,off)

# Cross-check the degree budget and one integer determinant using only feasible
# common faces for S: no inversion identity or period formula in this check.
S2 = []
for p in Bnd:
    zeros = faces(cc,p,E)
    assert all(not L>>g and L.bit_count() <= 3 for L in zeros)
    S2.append([(-2)**(p^x).bit_count() *
               sum(3**(3-L.bit_count()) for L in zeros if not (p^x)&~L)
               for x in Bnd])
det2 = int(DomainMatrix.from_list(S2,ZZ).det())
print("formal Euler coefficients checked:",euler_checks)
print("predicted degree in q, face leading degree:",2*degree,6*len(Bnd))
print("face det S(2), published RHS(2):",det2,rhs2)
assert degree == 3*len(Bnd) and det2 == rhs2
```
