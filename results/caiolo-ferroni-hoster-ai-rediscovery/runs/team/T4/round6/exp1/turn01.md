```python
from itertools import combinations, permutations, product
from functools import cache
from math import comb, factorial
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

@cache
def block(n, t):
    triples = [sum(1 << i for i in c) for c in combinations(range(n), 3)]
    def first(start, chosen):
        if len(chosen) == t:
            return chosen
        for i in range(start, len(triples) - (t - len(chosen)) + 1):
            a = triples[i]
            if all((a & b).bit_count() <= 1 for b in chosen):
                ans = first(i + 1, chosen + (a,))
                if ans is not None:
                    return ans
    packing = first(0, ())
    assert packing is not None
    exc = set(packing)
    support = sorted({i for a in packing for i in range(n) if a >> i & 1})
    supp = sum(1 << i for i in support)
    autos = []
    for p in permutations(support):
        def image(a):
            return sum(1 << y for x, y in zip(support, p) if a >> x & 1)
        if all(image(a) in exc for a in exc):
            autos.append(p)
    canon = {}
    for a in range(1 << n):
        if a & ~supp or a in canon:
            continue
        for p in autos:
            b = sum(1 << y for x, y in zip(support, p) if a >> x & 1)
            canon[b] = a
    ids, reps, lookup = [], [], {}
    for a in range(1 << n):
        key = (canon[a & supp], (a & ~supp).bit_count())
        if key not in lookup:
            lookup[key] = len(reps)
            reps.append(a)
        ids.append(lookup[key])
    m = len(reps)
    mult = np.bincount(ids, minlength=m)
    U = np.zeros((m, m), dtype=np.int64)
    for i, a in enumerate(reps):
        for b, j in enumerate(ids):
            if a & b == a:
                U[i, j] += 1
        assert U[i].sum() == 1 << (n - a.bit_count())
    def rank(a):
        return min(3, a.bit_count()) - (a in exc)
    size = np.array([a.bit_count() for a in reps])
    rk = np.array([rank(a) for a in reps])
    loss = np.array([any(rank(a ^ (1 << i)) < rank(a)
                         for i in range(n) if a >> i & 1) for a in reps])
    flat = np.array([all(rank(a | (1 << i)) > rank(a)
                         for i in range(n) if not (a >> i & 1)) for a in reps])
    return size, rk, loss, flat, mult, csr_matrix(U), packing

def zeta(arr, mats):
    for axis, mat in enumerate(mats):
        a = np.moveaxis(arr, axis, 0)
        arr = np.moveaxis((mat @ a.reshape(a.shape[0], -1)).reshape(a.shape), 0, axis)
    return arr

P, Q = 2**40, 2**40 - 1
mods = np.array([P, Q], dtype=np.int64)
# Thm 4.9: H(1) <= 2^16 times the number of maximal flags.
assert (1 << 16) * factorial(21) // factorial(4) < P * Q
assert (1 << 21) * P < 2**63

def compute(h, L, j):
    ns = (7-h, 7, 7+h)
    bs = [block(n,t) for n,t in zip(ns, (j, 2*L-2*j, j))]
    def axes(i):
        return np.ix_(*(b[i] for b in bs))
    s0,s1,s2 = axes(0)
    size = s0+s1+s2
    r0,r1,r2 = axes(1)
    raw = r0+r1+r2
    rn = np.minimum(4, raw)
    # np.ix_ converts Boolean inputs to indices; broadcast the masks directly.
    def masks(i):
        return bs[0][i][:,None,None], bs[1][i][None,:,None], bs[2][i][None,None,:]
    a,b,c = masks(2)
    cyclic = (raw > 4) | ~(a | b | c)
    a,b,c = masks(3)
    flat = ((raw < 4) & a & b & c) | (size == 21)
    a,b,c = axes(4)
    wt = a*b*c
    mats = [b[5] for b in bs]
    counts = np.zeros((5,22), dtype=np.int64)
    np.add.at(counts, (rn.ravel(), size.ravel()), wt.ravel())
    expected = np.zeros_like(counts)
    for v in product(*(range(n+1) for n in ns)):
        expected[min(4,sum(min(k,3) for k in v)), sum(v)] += (
            comb(ns[0],v[0])*comb(ns[1],v[1])*comb(ns[2],v[2]))
    expected[2,3] += 2*L
    expected[3,3] -= 2*L
    expected[3,4] += 28*L
    expected[4,4] -= 28*L
    assert np.array_equal(counts,expected) and counts.sum() == 2**21
    hist = []
    for rank in (2,3):
        hist.append({k:int(wt[flat & (rn==rank) & (size==k)].sum())
                     for k in np.unique(size[flat & (rn==rank)]).tolist()})
    planes = np.where(flat & (rn==3), (size-3)*(size-4)//2, 0)
    incidence = int((wt * (flat & (rn==2) & (size==3)) * zeta(planes,mats)).sum())
    assert incidence == 12*L + j*h*h

    dr = np.where(cyclic,17-size+rn,-1)
    shape = dr.shape
    layers = [np.flatnonzero(dr.ravel()==k) for k in range(18)]
    assert layers[17].tolist()==[0] and len(layers[0])==1
    F = np.zeros((dr.size,18,2),dtype=np.int64)
    F[layers[0],0,:] = 1
    H = np.zeros((18,2),dtype=np.int64)
    xH = np.zeros((19,2),dtype=np.int64)
    for k, ids in enumerate(layers):
        arr = np.zeros((dr.size,k+1,2),dtype=np.int64)
        arr[ids] = F[ids,:k+1] % mods
        assert np.array_equal(arr[ids],arr[ids,::-1])
        Z = zeta(arr.reshape(shape+(2*(k+1),)),mats).reshape(arr.shape) % mods
        gap = 17-k
        H[gap:gap+k+1] += (-1)**gap * Z[0]
        xH[:k+1] += (-1)**gap * Z[0]
        for ell in range(k+1,18):
            gap = ell-k
            target = layers[ell]
            V = Z[target] * (-1 if gap%2==0 else 1)
            for shift in range(gap+1):
                F[target,shift:shift+k+1] += V
    H %= mods
    assert np.array_equal(H,xH[1:] % mods) and not np.any(xH[0] % mods)
    H = [int(u)+P*((int(v)-int(u))%Q) for u,v in H]
    assert H[17]==0 and H[:17]==H[:17][::-1]
    assert H[0] == sum((-1)**k*int(counts[k,k]) for k in range(5))
    g = []
    for i in range(9):
        g.append(H[i]-sum(c*comb(16-2*k,i-k) for k,c in enumerate(g)))
    assert min(g)>0
    assert H[:17] == [sum(c*comb(16-2*k,i-k) for k,c in enumerate(g)
                           if 0<=i-k<=16-2*k) for i in range(17)]
    return tuple(g), H[:17], hist, incidence, int(wt[cyclic].sum())

X = sp.Symbol("x")
def sturm(H):
    f = sp.Poly.from_list(H[::-1],X,domain=sp.ZZ).sqf_part()
    seq = [f, f.diff()]
    while seq[-1].degree()>0:
        a,b = seq[-2:]
        p = -a.prem(b)
        if b.LC()<0 and (a.degree()-b.degree()+1)%2:
            p = -p
        assert not p.is_zero
        seq.append(p.primitive()[1])
    def variations(vals):
        s = [1 if v>0 else -1 for v in vals if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (f.degree(),variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.eval(0) for p in seq]),variations([p.LC() for p in seq]))

G = {}
for h, Lmax in ((1,3),(2,2)):
    for L in range(1,Lmax+1):
        for j in range(L+1):
            g,H,hist,I,nf = compute(h,L,j)
            G[h,L,j] = g
            if j==0:
                ref = hist
            assert hist==ref
            cert = sturm(H)
            print("case",h,L,j,"hist",hist if j==0 else "=","inc",I,
                  "dual_flats",nf,"Sturm(deg,V-,V0,V+)",cert,flush=True)
            if cert!=(16,16,0,0):
                print("INSPECT",h,L,j,"H",H,"G",g,flush=True)
    mid = tuple(b-a for a,b in zip(G[h,1,0],G[h,2,0]))
    base = tuple(a-b for a,b in zip(G[h,1,0],mid))
    move = tuple(b-a for a,b in zip(G[h,1,0],G[h,1,1]))
    assert all(g==tuple(a+L*b+j*c for a,b,c in zip(base,mid,move))
               for (hh,L,j),g in G.items() if hh==h)
    print("G=base+L*mid+j*move",h,"\nbase",base,"\nmid",mid,"\nmove",move,flush=True)

def signat(g,t):
    n,d = t.numerator,t.denominator
    v = sum(c*n**i*d**(len(g)-1-i) for i,c in enumerate(g))
    return (v>0)-(v<0)
def cuts(gs):
    for subdivision in (1,4,16,64):
        found = []
        want = -1
        for e in range(-60,30):
            for m in range(subdivision,2*subdivision):
                t = -Fraction(2)**e * Fraction(m,subdivision)
                if all(signat(g,t)==want for g in gs):
                    found.append(t)
                    want = -want
                    if len(found)==7:
                        return [str(t) for t in found]
    return None

print("common cuts from 0 to -infinity",cuts(list(G.values())))
for h,L in sorted({(h,L) for h,L,j in G}):
    print("endpoint cuts",h,L,cuts([G[h,L,0],G[h,L,L]]))
print("nonempty block packings (one-based):")
for n,t in sorted({(n,t) for h,L,j in G
                   for n,t in zip((7-h,7,7+h),(j,2*L-2*j,j)) if t}):
    print(n,t,["".join(str(i+1) for i in range(n) if a>>i&1)
               for a in block(n,t)[6]])
```
