```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb, isqrt, prod
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
I = tuple(range(9))
g = 9
ALL = 511
labels = "ABCDEFXYZ"
def mask(S):
    return sum(1 << i for i in S)
def subs(m):
    j = m
    while True:
        yield j
        if not j:
            break
        j = (j-1) & m
def sg(x):
    return (x > 0) - (x < 0)
def cross(u,v):
    a,b,c = u
    x,y,z = v
    return (b*z-c*y, c*x-a*z, a*y-b*x)
def meet(a,b,c,d):
    v = cross(cross(a,b),cross(c,d))
    assert v[2]
    return tuple(sg(v[2])*x for x in v)

A,B,C,D,E,F = [(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
pts = [A,B,C,D,E,F,meet(A,E,B,D),meet(A,F,C,D),meet(B,F,C,E)]
old = {s:sg(sum(x*y for x,y in zip(cross(pts[s[0]],pts[s[1]]),pts[s[2]])))
       for s in combinations(I,3)}
assert old[6,7,8] == 0
old[6,7,8] = 1
def parity(s):
    return (-1)**sum(a>b for a,b in combinations(s,2))
def chi(a,b,c):
    s = (a,b,c)
    return 0 if len(set(s))<3 else parity(s)*old[tuple(sorted(s))]

lines = {}
pairs = {}
cuts = []
for i,j in combinations(I,2):
    v = [chi(i,j,k) for k in I]
    L = mask(k for k in I if not v[k])
    if L not in lines:
        lines[L] = (len(lines),i,j)
        cuts.append((ALL^L, mask(k for k in I if v[k]>0)))
    h,a,b = lines[L]
    k = next(k for k in I if v[k])
    pairs[i,j] = (0 if h==0 else 1<<(h-1), v[k]*chi(a,b,k))
assert len(lines)==20 and list(lines)[0]==7

# Full chirotope sign axiom: the nonzero alternating products must have both signs.
# Bit w in `valid` represents one of the 2^19 normalized extension assignments.
@lru_cache(None)
def ext(a,b,c):
    s = (a,b,c)
    if len(set(s))<3:
        return None
    if g not in s:
        v = chi(*s)
        return (0,v) if v else None
    i,j,_ = sorted(s)
    m,v = pairs[i,j]
    return m,parity(s)*v

relations = set()
for i,j in combinations(range(10),2):
    for J in combinations(range(10),4):
        terms = []
        for k,x in enumerate(J):
            v = ext(i,j,x)
            u = ext(*(J[:k]+J[k+1:]))
            if v and u:
                terms.append((v[0]^u[0], (-1)**k*v[1]*u[1]))
        if terms:
            m,s = terms[0]
            dif = {(n^m,t*s) for n,t in terms}
            if (0,-1) not in dif:
                relations.add(tuple(sorted(dif-{(0,1)})))
NWORDS = 1<<19
ones = (1<<NWORDS)-1
varbits = []
for h in range(19):
    stride = 1<<h
    varbits.append((ones//((1<<stride)+1))<<stride)
valid = ones
for rel in sorted(relations):
    good = 0
    for m,s in rel:
        bits = 0
        while m:
            low = m & -m
            bits ^= varbits[low.bit_length()-1]
            m ^= low
        good |= bits if s==1 else ones^bits
    valid &= good
words = np.flatnonzero(np.unpackbits(
    np.frombuffer(valid.to_bytes(NWORDS//8,"little"),dtype=np.uint8),
    bitorder="little")).tolist()
assert words
print("Normalized extensions:",len(words),"of",NWORDS,
      "; full GP tests per assignment:",45*210,
      "; first/last words:",hex(words[0]),hex(words[-1]),flush=True)

# Primal signed circuits are dual cocircuits. Those avoiding g detect infinity.
circ = []
rays = []
for s,v in old.items():
    if v:
        continue
    a,b,c = s
    k = next(k for k in I if k not in s and chi(a,b,k))
    signs = (chi(b,c,k),-chi(a,c,k),chi(a,b,k))
    L = mask(s)
    plus = mask(i for i,v in zip(s,signs) if v>0)
    circ.append((L,plus))
    rays.append((ALL^L,L,plus))
for s in combinations(I,4):
    v = [(-1)**k*old[s[:k]+s[k+1:]] for k in range(4)]
    if all(v):
        circ.append((mask(s),mask(i for i,x in zip(s,v) if x>0)))
def orth(p,supp,plus):
    return ((p^plus)&supp) not in (0,supp)
acy = [p for p in range(512) if all(orth(p,s,v) for s,v in circ)]
central = [p for p in range(512) if all(orth(p,s,v) for s,v in cuts)]
assert len(rays)==8 and len(acy)==58 and len(central)==422

# Symbolic local Schur block: the inverse on the whole cube is a tensor
# product. Invert its antipodal principal 2-by-2 block, NOT its diagonal.
bs = sp.symbols("b0:6")
for b in bs:
    T = sp.Matrix([[1,b],[b,1]])
    assert T*sp.Matrix([[1,-b],[-b,1]]) == (1-b*b)*sp.eye(2)
f = prod(1-b*b for b in bs)
a = prod(-b for b in bs)
R = f/(1-a*a)*sp.Matrix([[1,-a],[-a,1]])
assert (R*sp.Matrix([[1,a],[a,1]])/f-sp.eye(2)).applyfunc(sp.cancel)==sp.zeros(2)
assert sp.cancel(R[0,0]-f/(1-prod(bs)**2))==0 and R[0,0]==R[1,1]

# Separately check all cross-block cancellations. A retained residual on K
# pairs to zero with every word whose K-restriction is not a missing antipode.
# Include even the nonfeasible completions at each distinct H.
missing = dict(cuts)
cross_counts = Counter()
for K,_,_ in rays:
    u = missing[K]
    for p in central:
        assert orth(p,K,u)
        cross_counts["ordinary"] += 1
    for H,L,v in rays:
        if K==H:
            continue
        for direction in (v,L^v):
            for j in subs(H):
                assert orth(direction|j,K,u)
                cross_counts["distinct circuit-hyperplanes"] += 1
print("Local diagonal = prod_i(1-b_i^2)/(1-b_K^2); cross checks:",
      dict(cross_counts),flush=True)

# Compute the published RHS from ranks, flat-lattice Möbius functions and duals.
bases = [s for s,v in old.items() if v]
bm = [mask(s) for s in bases]
rp = [min(2,j.bit_count())+int(any(j&b==b for b in bm)) for j in range(512)]
def rn(j):
    return j.bit_count()-3+rp[ALL^j]
def flats(U,r):
    return sorted((j for j in subs(U)
                   if all(r(j|b)>r(j) for b in (1<<i for i in I if (U^j)>>i&1))),
                  key=int.bit_count)
def invariants(U,r):
    if any(r(1<<i)==0 for i in I if U>>i&1):
        return 0,0
    mob = {}
    d = r(U)
    for j in flats(U,r):
        mob[j] = -sum(v for k,v in mob.items() if k&j==k) if j else 1
    return ((-1)**(d-1)*sum(v*(d-r(j)) for j,v in mob.items()) if d else 0,
            (-1)**d*mob[U])
pred = Counter()
for K in flats(ALL,rn):
    if K==ALL or any(rn(K^(1<<i))<rn(K) for i in I if K>>i&1):
        continue
    beta = invariants(ALL^K,lambda j:rn(K|j)-rn(K))[0]
    mu = invariants(K,lambda j:j.bit_count()-rn(K)+rn(K^j))[1]
    pred[(ALL^K).bit_count()] += beta*mu
assert pred=={9:13,3:8}
print("Exponents from definition:",dict(pred),flush=True)

# Every primal circuit containing g is a basis triple plus g: no (i,j,g)
# vanishes. Its complementary six zeros in the dual have rank 6-3+3=6.
# All feasible zero sets are subsets of these feasible vertex zero sets.
assert all((ALL^b).bit_count()-3+rp[b]==6 for b in bm)
bm_np = np.array(bm,dtype=np.int32)
acy_np = np.array(acy,dtype=np.int32)
J = np.arange(512,dtype=np.int32)
down = (bm_np[:,None]&J)==0
pack = np.array([1<<(8*(6-j.bit_count())) if j.bit_count()<=6 else 0
                 for j in range(512)],dtype=np.uint64)
@lru_cache(None)
def hpoly(code):
    counts = [(code>>(8*k))&255 for k in range(7)]
    return tuple(sum(counts[k]*comb(k,i)*(-1)**(k-i) for k in range(i,7))
                 for i in range(7))
def face_matrix(w):
    ps = {(i,j):s*(-1 if w&m else 1) for (i,j),(m,s) in pairs.items()}
    vp = []
    for a,b,c in bases:
        s = old[a,b,c]
        # Alternating signed dependence on a,b,c,g, normalized to g positive.
        vp.append((int(-s*ps[b,c]>0)<<a)|(int(s*ps[a,c]>0)<<b)|
                  (int(-s*ps[a,b]>0)<<c))
    inc = ((acy_np[:,None]^np.array(vp))&bm_np)==0
    keep = inc.any(axis=1)
    P = acy_np[keep]
    assert len(P)==20
    # A face of bounded p is specified by its zero set J. It exists iff
    # some incident vertex has all of J zero; it is common to q iff D ⊆ J.
    face = np.array([down[row].any(axis=0) for row in inc[keep]])*pack
    for i in range(9):
        z = face.reshape(20,-1,2,1<<i)
        z[:,:,0,:] += z[:,:,1,:]
    diff = P[:,None]^P
    codes = face[np.arange(20)[:,None],diff]
    assert np.array_equal(codes,codes.T)
    return [[(int(diff[i,j]).bit_count(),hpoly(int(codes[i,j]))) for j in range(20)]
            for i in range(20)]

# Exact integer polynomial recovery, followed by the two requested monic
# remainders over Z. On |q|=1, Hadamard and Cauchy bound EACH coefficient
# of det S by sqrt(product of row squared-norm bounds). Choose t=Q^2
# larger than twice that bound, so balanced-radix decoding is unique.
def detsym(A):
    A = [r[:] for r in A]
    n = len(A)
    prev = 1
    for i in range(n-1):
        p = A[i][i]
        if not p:
            return int(sp.Matrix(original_matrix).det(method="domain-ge"))
        for j in range(i+1,n):
            x = A[i][j]
            for k in range(j,n):
                A[j][k] = (p*A[j][k]-x*A[i][k])//prev
        prev = p
    return A[-1][-1]
def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v
def power(a,k):
    v = [1]
    for _ in range(k):
        v = mul(v,a)
    return v
phi3 = power([1,1,1],21)
phi9 = power([1,0,0,1,0,0,1],13)
target = mul(phi3,phi9)
def rem(a,b):
    a = a[:]
    while len(a)>=len(b):
        top = a.pop()
        offset = len(a)-len(b)+1
        for j,v in enumerate(b[:-1]):
            a[offset+j] -= top*v
    return tuple(a)
@lru_cache(None)
def residues(poly):
    a = list(poly)
    return any(rem(a,phi3)),any(rem(a,phi9))
def evaluate(h,t):
    v = 0
    for x in h[::-1]:
        v = v*t+x
    return v

forms = Counter()
widths = Counter()
seen = 0
for w in words:
    S = face_matrix(w)
    bound = isqrt(prod(sum(sum(map(abs,h))**2 for d,h in row) for row in S))
    k = max(1,((2*bound+1).bit_length()+1)//2)
    T = 1<<(2*k)
    ev = {h:evaluate(h,T) for row in S for d,h in row}
    original_matrix = [[(-1)**d*(ev[h]<<(k*d)) for d,h in row] for row in S]
    value = detsym(original_matrix)
    poly = []
    for _ in range(121):
        digit = value&(T-1)
        if digit>=T//2:
            digit -= T
        poly.append(digit)
        value = (value-digit)>>(2*k)
    assert value==0 and poly[0]==1
    r3,r9 = residues(tuple(poly))
    if r3 or r9 or poly!=target:
        print("FAILING WORD",hex(w),"line order",list(lines),
              "coefficients low-to-high",poly,
              "remainders",rem(poly,phi3),rem(poly,phi9),flush=True)
        break
    seen += 1
    forms[tuple(sorted(S[i][i][1] for i in range(20)))] += 1
    widths[2*k] += 1
    if seen==1 or seen%100==0:
        print("Both exact remainders zero:",seen,"elapsed",round(monotonic()-start,1),
              flush=True)
    if monotonic()-start>265:
        break
print("Finished",seen,"of",len(words),"; diagonal h-multisets",len(forms),
      "; radix bit widths",dict(widths),"; elapsed",round(monotonic()-start,1))
```
