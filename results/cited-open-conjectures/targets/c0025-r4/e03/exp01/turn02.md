```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Coordinates on the torus are evaluations of the four simple roots.
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]])
S = []
for i in range(4):
    s = I.copy()
    s[:,i] -= A[i]
    S.append(s)
F = np.diag([2,2,1,1]) @ I[::-1]
assert np.array_equal(F @ F, 2*I)
assert all(np.array_equal(F @ S[i], S[3-i] @ F) for i in range(4))

def group(indices):
    W, Wi, words, idx = [I], [I], ['e'], {I.tobytes():0}
    for j,w in enumerate(W):
        for h in indices:
            v = w @ S[h]
            if v.tobytes() not in idx:
                idx[v.tobytes()] = len(W)
                W.append(v)
                Wi.append(S[h] @ Wi[j])
                words.append(words[j].lstrip('e') + str(h+1))
    return np.stack(W), np.stack(Wi), words, idx

W, Wi, words, ix = group(range(4))
J = {ix[x.tobytes()] for x in group([1,2])[0]}
assert len(W) == 1152 and len(J) == 8
sigma_i = (F @ Wi @ F)//2
assert np.array_equal(2*sigma_i, F @ Wi @ F)
parts, seen, allowed = [], set(), set()
for i,w in enumerate(W):
    if i not in seen:
        orbit = {ix[x.tobytes()] for x in (W @ w @ sigma_i)}
        assert not (orbit & seen)
        seen |= orbit
        parts.append((i,len(orbit)))
        if orbit & J:
            allowed |= orbit
assert len(seen) == 1152
print("twisted types:",len(parts),"W elements in Levi types:",len(allowed),flush=True)

# A lattice L of character equations represents its common kernel in the
# torus. Column Hermite form makes sums canonical; 2-saturation preserves
# every odd-order point. All T_w have odd order.
@lru_cache(None)
def matrix(L):
    return sp.Matrix(4,len(L),lambda i,j:L[j][i])

def hkey(M):
    H = hermite_normal_form(M)
    return tuple(tuple(map(int,H[:,j])) for j in range(H.cols))

@lru_cache(None)
def sat(L):
    for mask in range(1,1 << len(L)):
        c = tuple(sum(v[j] for i,v in enumerate(L) if mask >> i & 1)
                  for j in range(4))
        if not any(a % 2 for a in c):
            return sat(hkey(matrix(L + (tuple(a//2 for a in c),))))
    return L

@lru_cache(None)
def join(L,M):
    if not L or L == M:
        return M
    if not M:
        return L
    return sat(hkey(matrix(L+M)))

@lru_cache(None)
def fixed_lattice(i):
    return sat(hkey(sp.Matrix((W[i]-I).T.tolist())))

def stable_lattice(L,K):
    B = matrix(L)
    return sat(hkey(sp.Matrix.hstack(B,K*B,K**2*B,K**3*B)))

def torsion_index(L):
    if not L:
        return 1
    B = matrix(L)
    g = 0
    for rows in combinations(range(4),len(L)):
        g = gcd(g,int(B.extract(rows,range(len(L))).det()))
    return g

def order_with(L,E):
    H = hermite_normal_form(E.row_join(matrix(L)))
    return int(sp.prod(H[i,i] for i in range(4)))

def residues(M):
    a, out = 2 % M, []
    while a not in out:
        out.append(a)
        a = (2*a) % M
    return out

z = sp.Symbol('z')
def interpolate(values):
    return sp.Poly(sp.interpolate(values,z),z).as_expr()

types = []
for i,mult in parts:
    K = sp.Matrix((W[i] @ F).T.tolist())
    den = (z*K-sp.eye(4)).det().expand()
    if den.subs(z,2) < 0:
        den = -den
    if i in allowed:
        types.append((mult,den,1,{0:sp.Integer(0)}))
        print(words[i],mult,"|T| =",sp.factor(den),"fully covered",flush=True)
        continue

    # On T_w, membership in T_u is equivalent to being fixed by u*w^-1.
    # Close its equations under K: zK acts as the identity on the character
    # quotient of T_w, and z=2^m is invertible on odd-order points.
    raw = {fixed_lattice(ix[(W[u] @ Wi[i]).tobytes()]) for u in allowed}
    bad = {stable_lattice(L,K) for L in raw}
    coeff = {():1}
    for L in sorted(bad,key=lambda a:(len(a),a)):
        diff = Counter()
        for M,v in coeff.items():
            diff[join(M,L)] -= v
        for M,v in diff.items():
            coeff[M] = coeff.get(M,0)+v
            if not coeff[M]:
                del coeff[M]

    # On Z^4/L, the free quotient contributes an absolute determinant
    # of degree <=4 and the torsion contributes a factor periodic in z.
    # K has all eigenvalues of modulus sqrt(2), so the determinant's
    # sign cannot change on z>=2. Thus five evaluations suffice on each
    # residue class; a sixth is used as an independent arithmetic check.
    period = lcm(*(torsion_index(L) for L in coeff))
    assert period % 2 == 1
    polys = {}
    for a in residues(period):
        start = 2 + (a-2) % period
        vals = []
        for j in range(6):
            t = start+j*period
            E = t*K-sp.eye(4)
            val = sum(v*order_with(L,E) for L,v in coeff.items())
            vals.append((t,val))
        polys[a] = interpolate(vals[:5])
        assert polys[a].subs(z,vals[5][0]) == vals[5][1]
    types.append((mult,den,period,polys))
    print(words[i],mult,"|T| =",sp.factor(den),"IE terms",len(coeff),
          "period",period,"|T outside|",{a:str(sp.factor(p)) for a,p in polys.items()},
          flush=True)

M = lcm(*(period for _,_,period,_ in types))
for a in residues(M):
    delta = sp.cancel(sum(mult*ps[a%h]/den for mult,den,h,ps in types)/1152)
    gap = sp.cancel(delta-sp.Rational(89,325))
    n,d = sp.fraction(gap)
    if d.subs(z,2) < 0:
        n,d = -n,-d
    co = [sp.Poly(p,z).shift(2).all_coeffs() for p in (n,d)]
    print("z mod",M,"=",a,"limit",sp.limit(delta,z,sp.oo),
          "minimum numerator/denominator coefficients after z=2+y:",
          [min(c) for c in co],flush=True)

for m in (1,2,3,4):
    t = 2**m
    q = 2*t*t
    delta = sum(Fraction(mult*int(ps[t%h].subs(z,t)),int(den.subs(z,t)))
                for mult,den,h,ps in types)/1152
    G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    assert (G*delta).denominator == 1
    print("q, degree, delta, D, gap:",q,(q+1)*(q**3+1)*(q**6+1),
          delta,G*delta,delta-Fraction(89,325))
```
