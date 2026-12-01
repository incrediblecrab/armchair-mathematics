```python
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic

# In each nonempty block choose unshifted representatives summing to w.
# This requires flipping one leg in the original second block. Present
# the ambient space using the leg representatives and the central space
# <v,w>, with just these two block-sum relations. After contraction,
# a nonempty residual block can again be normalized by flipping one leg.
# An exhausted block instead imposes w+p*v=0, p its shift parity.
# R is a bitmask for the subspace killed in <v,w> (v=1, w=2).
spaces = (1, 3, 5, 9, 15)
def adjoin(R, y):
    return R | sum(1 << (i ^ y) for i in range(4) if (R >> i) & 1)

central = {}
for R in spaces:
    for tip in (0,1):
        for extra in (0,1):
            for u in (0,2,3):
                for v in (0,2,3):
                    S = R
                    for y in (tip, 2*extra, u, v):
                        S = adjoin(S,y)
                    valid = bool(S & 2) == bool(tip) and bool(S & 4) == bool(extra)
                    central[R,tip,extra,u,v] = S if valid else 0

@cache
def options(n, tip):
    # (residual leg count, imposed central relation, multiplicity)
    if n == 0:
        return ((0,0,1),)
    out = [(m,0,comb(n,m)*(1 if tip else (1 << (n-m))))
           for m in range(1,n+1)]
    if tip:
        out.append((0,2,1))
    else:
        out.extend(((0,2,1 << (n-1)), (0,3,1 << (n-1))))
    return tuple(out)

cdim = {R: 3-R.bit_count().bit_length() for R in spaces}
MAX = 80
bits = ((1 << MAX)*(2*MAX+2)**MAX).bit_length()
X = 1 << bits
low = X-1

@cache
def packed(a,b,R):
    r = max(0,a-1) + max(0,b-1) + cdim[R]
    if not r:
        return 1
    sums = [0]*(r+1)
    diagonal = 0
    for tip in (0,1):
        if R & 2 and not tip:
            continue
        for extra in (0,1):
            if R & 4 and not extra:
                continue
            for i,u,A in options(a,tip):
                ri = max(0,i-1)
                for j,v,B in options(b,tip):
                    S = central[R,tip,extra,u,v]
                    if not S or ((i == 1 or j == 1) and S & 12):
                        continue
                    # Every omitted element must remain nonzero. For a block
                    # of size >=2 every remaining leg has a free coordinate;
                    # for a singleton its two elements are w and w+v.
                    d = r-ri-max(0,j-1)-cdim[S]
                    assert d >= 0
                    if not d:
                        diagonal += A*B
                    else:
                        value = packed(i,j,S) if i <= j else packed(j,i,S)
                        sums[d] += A*B*value
    assert diagonal == sums[r] == 1, (a,b,R,r,diagonal,sums[r])
    # W H = Y, W_d=(-1)^d[X^(d+1)-1]/(X-1), Y_d=(-X)^d.
    numerator = 0
    for d,s in enumerate(sums):
        if s:
            term = (s << (bits*(d+1))) - s
            numerator += -term if d & 1 else term
    q, rem = divmod(numerator, low)
    assert not rem
    return ((-1 if r & 1 else 1) << (bits*r))-q

def gamma(H):
    a = list(H)
    d = len(a)-1
    assert a == a[::-1]
    out = []
    for i in range(d//2+1):
        out.append(a[i])
        for j in range(d-2*i+1):
            a[i+j] -= out[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(out)

def base(r,k):
    n = packed(k,r-k,1)
    H = tuple((n >> (bits*j)) & low for j in range(r))
    assert n == sum(c << (bits*j) for j,c in enumerate(H))
    return gamma(H)

def scaled(g,t):
    n,d = t.numerator,t.denominator
    v,p = g[-1],1
    for c in reversed(g[:-1]):
        p *= d
        v = n*v + p*c
    return v

def cuts(polys,r):
    D = (r-1)//2
    assert all(len(g)==D+1 and min(g[0],g[-1])>0 for g in polys)
    for mesh in (1,4,16):
        ans = []
        for e in range(-r-3, r+4):
            for m in range(mesh,2*mesh):
                t = -Fraction(m << max(e,0), mesh << max(-e,0))
                s = (-1)**(1+len(ans))
                if all(s*scaled(g,t)>0 for g in polys):
                    ans.append(t)
                    if len(ans)==D-1:
                        return ans,mesh
    return None,0

known = {(5,2):(80,734,273), (6,2):(208,4629,6515),
         (6,3):(224,4841,6858), (7,2):(512,25292,89424,20241),
         (7,3):(576,27356,96314,21963)}
lines = triples = 0
strong = []
fallback = []
meshes = {}
A = [1]
start = monotonic()
for r in range(2,MAX+1):
    A = [(j+1)*(A[j] if j < r-1 else 0) +
         (r-j)*(A[j-1] if j else 0) for j in range(r)]
    if r < 5:
        continue
    E = gamma(A)
    gs = [base(r,k) for k in range(2,r//2+1)]
    for k,g in enumerate(gs,2):
        if (r,k) in known:
            assert g == known[r,k]
    # Test the whole nonnegative ray first; these separators automatically
    # certify both physical endpoints and every intermediate relaxation.
    ts,mesh = cuts(gs+[E],r)
    if ts:
        strong.append(r)
    else:
        ends = [tuple(a+(1 << (r-2))*b for a,b in zip(g,E)) for g in gs]
        ts,mesh = cuts(gs+ends,r)
        if ts:
            fallback.append(r)
        else:
            print("physical endpoints need per-k tests at rank",r,flush=True)
            print("bad k",[k for k,(g,e) in enumerate(zip(gs,ends),2)
                           if cuts([g,e],r)[0] is None],flush=True)
            break
    meshes[mesh] = meshes.get(mesh,0)+1
    lines += len(gs)
    triples += len(gs)*((1 << (r-2))+1)
    if r in (7,32,64,80):
        print("r",r,"cuts",','.join(map(str,ts)),flush=True)
    if r%8 == 0 or r==5 or monotonic()-start > 205:
        print("through",r,"lines",lines,"triples",triples,
              "last mesh",mesh,"cached contractions",packed.cache_info().currsize,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 205:
        break
print("ranks with full-ray certificate:",strong,
      "physical-range-only ranks:",fallback,"mesh counts:",meshes,flush=True)
```
