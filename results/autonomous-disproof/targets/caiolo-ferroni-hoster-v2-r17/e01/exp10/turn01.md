```python
from math import comb, prod, factorial, lcm
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

L = [sum(1 << ((i+j) % 7) for j in (0,1,3)) for i in range(7)]
is_m = np.array([bool(z & 1) for z in L])
ids = np.arange(4**7)
steps = 4**np.arange(7)
C = ((ids[:, None] // steps) % 4).astype(np.int16)
# Bipartite minimum vertex cover: fix its right-hand part T. Three copies
# suffice for matching since a support has only three right neighbors.
rank = np.full(len(ids), 7, dtype=np.int16)
for T in range(128):
    outside = np.array([bool(z & ~T) for z in L])
    rank = np.minimum(rank, T.bit_count() + C[:, outside].sum(axis=1))
flat = np.ones(len(ids), dtype=bool)
for i,s in enumerate(steps):
    j = ids[C[:,i] < 3]
    flat[j] &= rank[j+s] > rank[j]
R = [C[flat & (rank == r)] for r in range(8)]
print("flat orbit counts by rank:", [len(v) for v in R], flush=True)

# For fixed source flat, only 0->1, 0->2, 1->2 have nonunit
# extension weights: N, binom(N,2), N-1 respectively.
edges = {}
for r in range(1,8):
    for p in range(r):
        src, dst = R[p], R[r]
        inc = np.ones((len(dst),len(src)), dtype=bool)
        for i in range(7):
            inc &= dst[:,i,None] >= src[None,:,i]
        j,k = np.nonzero(inc)
        a,b = src[k],dst[j]
        sig = np.stack([((a[:,g] == lo) & (b[:,g] == hi)).sum(axis=1)
                        for g in (is_m,~is_m)
                        for lo,hi in ((0,1),(0,2),(1,2))], axis=1)
        signatures, ix = np.unique(sig, axis=0, return_inverse=True)
        ptr = np.r_[0,np.cumsum(np.bincount(j,minlength=len(dst)))]
        edges[p,r] = (k,ptr,ix.ravel(),signatures.tolist())

def calc(m,n,check=False):
    base = (m,comb(m,2),m-1,n,comb(n,2),n-1)
    V = [np.ones((1,1), dtype=np.int64)]
    F = [np.ones(1,dtype=np.int64)] if check else None
    for r in range(1,8):
        v = np.empty((len(R[r]),1<<(r-1)),dtype=np.int64)
        if check:
            f = np.zeros(len(R[r]),dtype=np.int64)
        for p in range(r):
            k,ptr,ix,signatures = edges[p,r]
            vals = np.array([prod(x**e for x,e in zip(base,s)) for s in signatures],
                            dtype=np.int64)
            W = csr_matrix((vals[ix],k,ptr),shape=(len(R[r]),len(R[p])))
            lo = (1<<(p-1)) if p else 0
            v[:,lo:lo+V[p].shape[1]] = W @ V[p]
            if check:
                d = r-p
                f -= (-1)**d * (2**(d+1)-1) * (W @ F[p])
        V.append(v)
        if check:
            F.append(f)
    # V[7] counts chains by interior rank mask. Subset inversion and Thm 4.9.
    beta = list(map(int,V[7][0]))
    for i in range(6):
        for s in range(64):
            if s & (1<<i):
                beta[s] -= beta[s^(1<<i)]
    gamma = [sum(beta[63^s] for s in range(32)
                 if not (s & (s<<1)) and s.bit_count()==j) for j in range(4)]
    if check:
        # Independent incidence inversion at x=2 (Props 4.6 and 4.7).
        h = sum((-2)**(7-r)*sum(map(int,F[r])) for r in range(8))
        assert h == sum(g*2**i*3**(6-2*i) for i,g in enumerate(gamma))
    return gamma

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

# Even the saturated flag count at these parameters is <= |E|^6:
# the first six steps can be specified by one new element each.
grid = [[calc(m,n,(m,n) in ((4,4),(10,12))) for n in range(4,13)]
        for m in range(4,11)]
print("Gamma(4,4), disc:", grid[0][0], disc(grid[0][0]))
print("grid discriminant min/max:", min(disc(g) for row in grid for g in row),
      max(disc(g) for row in grid for g in row), flush=True)

# Newton coefficients in binom(m-4,i) binom(n-4,j). Each type contributes
# degree <=2: before a jump to full, at most two labeled copies were chosen.
u,v = sp.symbols("u v")
def basis(x,k):
    return sp.Poly(prod(x-h for h in range(k)),u,v,domain=sp.QQ)/factorial(k)
U = [sp.Poly(basis(u,i),u,v,domain=sp.QQ) for i in range(7)]
Vv = [sp.Poly(basis(v,j),u,v,domain=sp.QQ) for j in range(9)]
P = [sp.Poly(0,u,v,domain=sp.QQ) for _ in range(4)]
for i in range(7):
    for j in range(9):
        col = [sum((-1)**(i+j-k-h)*comb(i,k)*comb(j,h)*grid[k][h][s]
                   for k in range(i+1) for h in range(j+1)) for s in range(4)]
        if any(col):
            print("Newton",i,j,*col)
            term = U[i]*Vv[j]
            for s in range(4):
                P[s] += term*col[s]
outside = calc(11,14,True)
assert outside == [p.eval({u:7,v:10}) for p in P]
print("off-grid check Gamma(11,14):",outside,flush=True)

D = disc(P)
def profile(Q):
    coeff = Q.coeffs()
    return (Q.total_degree(),len(coeff),sum(c<0 for c in map(Fraction,coeff)),
            min(coeff),Q.coeff_monomial(1))
print("shifted discriminant (total degree, terms, negative terms, minimum, constant):",
      profile(D), flush=True)
if not all(c >= 0 for c in D.coeffs()):
    for name,sub in (("m>=n",{u:u+v}),("n>=m",{v:v+u})):
        Q = sp.Poly(D.as_expr().subs(sub),u,v)
        print("cone",name,profile(Q),flush=True)

# Look for a short alternative certificate: two negative rationals at which
# every shifted power coefficient has the requisite sign.
mons = sorted(set.union(*(set(p.monoms()) for p in P)))
scale = lcm(*(int(c.q) for p in P for c in p.coeffs()))
rows = [[int(scale*p.coeff_monomial(mon)) for p in P] for mon in mons]
def sign_at(t):
    z,q = t.numerator,t.denominator
    vals = [a*q**3+b*z*q*q+c*z*z*q+d*z**3 for a,b,c,d in rows]
    if min(vals)>=0 and vals[mons.index((0,0))]>0: return 1
    if max(vals)<=0 and vals[mons.index((0,0))]<0: return -1
    return 0
pos,neg = [],[]
for q in range(1,65):
    for h in range(1,10*q+1):
        t = Fraction(-h,q)
        if t.denominator != q: continue
        s = sign_at(t)
        if s==1: pos.append(t)
        elif s==-1: neg.append(t)
    pairs = [(a,b) for a in pos for b in neg if a<b]
    if pairs:
        a,b = min(pairs,key=lambda ab:sum(abs(z.numerator)+z.denominator for z in ab))
        print("global cubic separators (+,-):",a,b,"; power coefficient scale:",scale)
        for t in (a,b,Fraction(0)):
            z,q = t.numerator,t.denominator
            vals = [A*q**3+B*z*q*q+C*z*z*q+E*z**3 for A,B,C,E in rows]
            print("t, min/max scaled coefficients, constant:",
                  t,min(vals),max(vals),vals[mons.index((0,0))])
        break
else:
    print("no common separators found")

# Exact negative-interval test on unbounded n slices. A positive constant
# and nonnegative shifted coefficients already exclude the entire half-line.
for m in (4,5,6,7,8,9,10,20,100,1000):
    Q = D.eval(u,m-4)
    if Q.TC()>0 and all(c>=0 for c in Q.all_coeffs()):
        print("m =",m,": no negative intervals for n>=4 (coefficient sign)")
    else:
        print("m =",m,": D(4) sign",sp.sign(Q.TC()),"isolated roots in n-4>=0:",
              Q.intervals(inf=0,eps=sp.Rational(1,1024)),flush=True)
```
