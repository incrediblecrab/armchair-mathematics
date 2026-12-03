```python
from itertools import combinations
from functools import lru_cache, reduce
from collections import Counter, defaultdict
from math import gcd, prod
from pathlib import Path

print("Local primary-source candidates:", [
    p.name for p in Path.cwd().iterdir() if p.is_file()
    and (p.suffix.lower() == ".pdf" or any(s in p.name.lower() for s in ("welker","varchenko","hochstattler","1805.07183")))
], flush=True)

def mask(xs):
    return sum(1 << x for x in xs)

def ix(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def subs(m):
    a = m
    while True:
        yield a
        if not a:
            break
        a = (a-1) & m

def parity(a):
    return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])

def alt(ch,a):
    return 0 if len(set(a)) != len(a) else parity(a)*ch[tuple(sorted(a))]

def dual(ch,n,r):
    out = {}
    for a in combinations(range(n), n-r):
        b = tuple(i for i in range(n) if i not in a)
        out[a] = parity(b+a)*ch[b]
    return out

ring = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
R = dict(zip(combinations(range(9),3), (1 if c=="+" else -1 for c in ring), strict=True))
# Internally 0,...,7 are surviving Ringel labels; 8,9,10 are the three columns.
N = {}
for a in combinations(range(11),4):
    s = tuple(i for i in a if i<8)
    N[a] = R[s] if len(s)==3 else R[s+(8,)] if len(s)==2 else 0
D = dual(N,11,4)
De = dict(D)
for a in combinations(range(11),6):
    De[a+(11,)] = next((v for i in range(11) if (v:=alt(D,a+(i,)))),0)
M = dual(De,12,7)
g = 1<<11
I, E = g-1, 2*g-1
S, T = 255, I^255
bases = [mask(a) for a,v in M.items() if v]
rk = [max((a&b).bit_count() for b in bases) for a in range(E+1)]
assert all(bool(N[a]) == (rk[g|mask(a)]==5) for a in N)

# Signed supports are (support, positive part).
coc, cir = set(), set()
for a in combinations(range(12),4):
    v = [alt(M,a+(i,)) for i in range(12)]
    s,p = mask(i for i,x in enumerate(v) if x),mask(i for i,x in enumerate(v) if x>0)
    if s:
        coc.update(((s,p),(s,s^p)))
for a in combinations(range(12),6):
    v = [(-1)**j*M[a[:j]+a[j+1:]] for j in range(6)]
    s,p = mask(i for i,x in zip(a,v) if x),mask(i for i,x in zip(a,v) if x>0)
    if s:
        cir.add((s,min(p,s^p)))
feas = [p for p in range(g,E+1) if all((p&s) not in (a,s^a) for s,a in cir)]
assert all((E^s).bit_count()==4 for s,p in coc if p&g)
alltop = feas + [E^p for p in feas]
inc = {p:[s for s,a in coc if p&s==a] for p in alltop}
strata = defaultdict(list)
for p in feas:
    supp = reduce(int.__or__,(s for s in inc[p] if not s&g),0)
    strata[I & ~supp].append(p)
print("Normal crossing; strata (finite zero mask, count):",
      sorted((k,len(v)) for k,v in strata.items()), flush=True)

flats = [a for a in range(E+1) if all(rk[a|1<<j]>rk[a] for j in ix(E^a))]
Ks = [a^g for a in flats if a&g]
@lru_cache(None)
def invariants(a,b):
    # beta and signed chi(-1) for (M|b)/a, by the subset expansion.
    r = rk[b]-rk[a]
    der = val = 0
    for u in subs(b^a):
        d = rk[b]-rk[a|u]
        sg = 1-2*(u.bit_count()%2)
        der += sg*d
        val += sg*(1-2*(d%2))
    return (der*(1 if r%2 else -1) if r else 0, val*(-1)**r)

# Compute the actual largest e-zero face for every (tope,e); separate both signs at e.
counts = defaultdict(lambda:[0,0])
for p in alltop:
    for e in range(12):
        bit = 1<<e
        s = reduce(int.__or__,(s for s in inc[p] if not s&bit),0)
        counts[E^s,p&s,e][bool(p&bit)] += 1
faces_seen, affine_exp = Counter(), Counter()
for (J,d,e),(neg,pos) in counts.items():
    beta = invariants(0,J)[0]
    assert neg==pos==beta
    faces_seen[J,e] += 1
    if not J&g and d&g:
        affine_exp[J,e] += pos
for J in flats:
    if not J:
        continue
    beta,t = invariants(0,J)[0],invariants(J,E)[1]
    for e in ix(J):
        assert faces_seen[J,e] == (t if beta else 0)
        if not J&g:
            assert 2*affine_exp[J,e] == beta*t
j9 = 1<<8
print("Largest-face audit: (flat,face,e) classes =",len(counts),
      "; full-flat counts per e-side =",counts[E,0,0],
      "; finite {9} central/affine exponents =",
      (2*affine_exp[j9,8],affine_exp[j9,8]), flush=True)

nonflat = 0
for J in flats:
    if not J or J&g:
        continue
    a = invariants(J,E)[1]//2
    b = sum(invariants(k|g,E)[1]*invariants(J,k|g)[0] for k in Ks if k!=I and not J&~k)
    assert a-b == invariants(J,E)[0]
    nonflat += J not in Ks
    if J==(1<<8 | 1<<9):
        print("Contract 9, then finite singleton 10: J={9,10} flat in M, not in N:",
              J not in Ks,"; total, earlier, remainder =",a,b,a-b)
print("Finite-flat brackets checked, including",nonflat,"finite flats not closed in M/g.")

# Scaled exact V; integer coefficients certify V_OO X = V_OK with X supported
# on lifts of local unbounded topes. V_OO is positive definite as a principal
# submatrix of the tensor product of [[1,b_i],[b_i,1]].
L = prod(range(2,13))
v = [L//prod(i+2 for i in ix(a)) for a in range(I+1)]
def solve_int(A,B):
    n,m = len(A),len(B[0])
    H = [x+y for x,y in zip(A,B)]
    prev = 1
    for k in range(n-1):
        piv = H[k][k]
        assert piv
        for i in range(k+1,n):
            c = H[i][k]
            H[i][k+1:] = [(piv*x-c*y)//prev for x,y in zip(H[i][k+1:],H[k][k+1:])]
        prev = piv
    den = H[-1][n-1]
    assert den
    X = [[0]*m for _ in range(n)]
    for i in reversed(range(n)):
        for j in range(m):
            X[i][j] = (den*H[i][n+j]-sum(H[i][k]*X[k][j] for k in range(i+1,n)))//H[i][i]
    return X,den

O = strata[0]
for k,other in [(T,S),(S,T)]:
    groups = defaultdict(list)
    for p in strata[k]:
        groups[p&~k].append(p)
    local_sizes, nnz = set(),set()
    maxO=maxCross=0
    for out,bs in groups.items():
        us = [o for o in O if o&~k==out]
        local_sizes.add((len(us),len(bs)))
        A = [[v[x^y] for y in us] for x in us]
        B = [[v[x^y] for y in bs] for x in us]
        X,den = solve_int(A,B)
        for j,p in enumerate(bs):
            col = [row[j] for row in X]
            h = reduce(gcd,col,abs(den))
            sparse = [(u,a//h) for u,a in zip(us,col) if a]
            nnz.add(len(sparse))
            for z in O+strata[other]:
                res = abs(sum(a*v[z^u] for u,a in sparse)-(den//h)*v[z^p])
                if z in strata[other]:
                    maxCross=max(maxCross,res)
                else:
                    maxO=max(maxO,res)
    print("Projected side",k,"local (unbounded,bounded)",sorted(local_sizes),
          "lifted supports",sorted(nnz),"max integer residuals O / incomparable",maxO,maxCross,flush=True)

# Independent common-face determinant: enumerate conformal cocircuit compositions,
# not inverse Varchenko entries. Every face of a bounded tope is bounded.
bounded = strata[I]
byface = defaultdict(list)
for j,p in enumerate(bounded):
    supports = {0}
    for c in inc[p]:
        supports |= {u|c for u in supports}
    for u in supports-{0}:
        assert u&g and rk[E^u]==(E^u).bit_count()
        byface[u,p&u].append(j)
n = len(bounded)
H = [[0]*n for _ in range(n)]
for (u,a),js in byface.items():
    w = 8**(4-rk[E^u])
    for j in js:
        for k in js:
            H[j][k] += w
for j,p in enumerate(bounded):
    for k,z in enumerate(bounded):
        H[j][k] *= (-3)**((p^z).bit_count())
def det_bareiss(H):
    n=len(H)
    prev=sign=1
    for k in range(n-1):
        if H[k][k]==0:
            s=next((i for i in range(k+1,n) if H[i][k]),None)
            if s is None:
                return 0
            H[k],H[s]=H[s],H[k]
            sign=-sign
        piv=H[k][k]
        for i in range(k+1,n):
            c=H[i][k]
            H[i][k+1:] = [(piv*x-c*y)//prev for x,y in zip(H[i][k+1:],H[k][k+1:])]
        prev=piv
    return sign*H[-1][-1]
det = det_bareiss(H)
exps = {}
for k in Ks:
    if k==I:
        continue
    # Spanning subsets of (N|k)^* are complements of independent sets of N|k.
    mu = abs(sum((-1)**((k^a).bit_count()) for a in subs(k) if rk[a|g]-1==a.bit_count()))
    power = mu*invariants(k|g,E)[0]
    if power:
        exps[k]=power
target = prod(((9**((I^k).bit_count())-1)//8)**p for k,p in exps.items())
print("Bounded block size, distinct common-face-sum keys:",n,len(byface))
print("RHS exponents by mask:",exps)
print("det(S_3) bit length:",det.bit_length(),"; det(S_3) - computed RHS =",det-target)
```
