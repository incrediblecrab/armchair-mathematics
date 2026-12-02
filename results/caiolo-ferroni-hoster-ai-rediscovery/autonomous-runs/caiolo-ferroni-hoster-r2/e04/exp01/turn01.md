```python
from itertools import combinations, accumulate
from math import comb
import numpy as np
import sympy as sp

D = set("123 124 135 146 156 236 245 256 345 346".split())
def relabel(S, a, b):
    tr = str.maketrans(a+b, b+a)
    return {''.join(sorted(t.translate(tr))) for t in S}

D7 = relabel(D, "6", "7")
families = {
    "A": D | D7 | {"167", "267"},
    "B": D | D7 | {"167", "467"},
    "C": D | relabel(D7, "1", "2"),
}
edges = list(combinations("1234567", 2))
def boundary(t):
    i,j,k = t
    weights = {(j,k):1, (i,k):-1, (i,j):1}
    return [weights.get(e,0) for e in edges]

minor = sp.Matrix([boundary(t) for t in sorted(D)]).T.extract(
    [i for i,e in enumerate(edges) if "1" not in e and "7" not in e], range(10))
print("D: absolute determinant after removing star rows =", abs(minor.det()), flush=True)
assert abs(minor.det()) == 2

def subset_ranks(T, p):
    cols = [[a % p for a in boundary(t)] for t in T]
    basis = [None]*len(edges)
    ranks = np.empty(1 << len(T), dtype=np.int8)
    def visit(start, mask, r):
        ranks[mask] = r
        for j in range(start,len(T)):
            v = cols[j]
            pivot = None
            for i in range(len(edges)-1,-1,-1):
                q = v[i]
                if not q:
                    continue
                if basis[i] is None:
                    pivot = i
                    inv = pow(q,-1,p)
                    basis[i] = [(a*inv) % p for a in v]
                    break
                v = [(a-q*b) % p for a,b in zip(v,basis[i])]
            visit(j+1, mask | (1 << j), r + (pivot is not None))
            if pivot is not None:
                basis[pivot] = None
    visit(0,0,0)
    return ranks

def incidence_step(k, rows, top=False):
    # A row (j,m,F) represents m strict subflats of rank j with polynomial F.
    length = k+1-int(top)
    delta = [0]*(length+1)
    for j,m,F in rows:
        e = k-j
        w = e+1-int(top)
        signed = m if e % 2 else -m
        for i,a in enumerate(F):
            delta[i] += signed*a
            delta[i+w] -= signed*a
    return list(accumulate(delta[:-1]))

def chow(rk):
    N = len(rk)
    full = N-1
    n = full.bit_length()
    r = int(rk[full])
    masks = np.arange(N,dtype=np.int32)
    pop = np.fromiter((i.bit_count() for i in range(N)), np.int8, N)
    flat = np.ones(N,dtype=bool)
    core = np.zeros(N,dtype=np.int32)
    for i in range(n):
        b = 1 << i
        pairs = rk.reshape(-1,2,b)
        equal = pairs[:,0,:] == pairs[:,1,:]
        flat.reshape(-1,2,b)[:,0,:] &= ~equal
        core.reshape(-1,2,b)[:,1,:] |= equal.astype(np.int32)*b

    # M|S is M|core(S) plus |S-core(S)| coloops. Thus equal keys have
    # isomorphic lower intervals, without assuming any symmetry of the ambient matroid.
    flats = masks[flat]
    keys = (core[flats] << 5) + pop[flats ^ core[flats]]
    _, first, inverse = np.unique(keys,return_index=True,return_inverse=True)
    reps = flats[first]
    ids = np.full(N,-1,dtype=np.int32)
    ids[flats] = inverse
    rr = [int(rk[t]) for t in reps]
    vals = [None]*len(reps)
    boolean = [[1]]
    for k in range(1,r+1):
        boolean.append(incidence_step(k, ((j,comb(k,j),boolean[j]) for j in range(k))))

    for u in sorted(range(len(reps)),key=rr.__getitem__):
        t = int(reps[u])
        k = rr[u]
        if core[t] == 0 and t != full:
            vals[u] = boolean[k]
            continue
        subs = np.array([0],dtype=np.int32)
        bits = t
        while bits:
            b = bits & -bits
            subs = np.concatenate((subs,subs+b))
            bits ^= b
        assert subs[-1] == t
        lower = ids[subs[:-1]]
        counts = np.bincount(lower[lower >= 0],minlength=len(reps))
        rows = ((rr[v],int(counts[v]),vals[v]) for v in np.flatnonzero(counts))
        vals[u] = incidence_step(k,rows,top=(t == full))

    H = vals[ids[full]]
    mu = int(np.where(pop[rk == r] % 2,-1,1).sum())
    assert len(H) == r and H == H[::-1] and H[0] == (-1)**r * mu
    return H,len(flats)

x = sp.Symbol("x")
def sturm(H):
    h = sp.Poly.from_list(H[::-1],x,domain=sp.ZZ)
    P = h.exquo(h.gcd(h.diff())).primitive()[1]
    seq = [P,P.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        a,b = seq[-2:]
        rem = a.prem(b)
        assert not rem.is_zero
        # prem = LC(b)^(deg(a)-deg(b)+1) times the rational remainder.
        if b.LC() < 0 and (a.degree()-b.degree()+1) % 2:
            rem = -rem
        seq.append((-rem).primitive()[1])
    def variations(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(int(a != b) for a,b in zip(signs,signs[1:]))
    return P.degree(), (
        variations([(-1)**s.degree()*s.LC() for s in seq]),
        variations([s.nth(0) for s in seq]),
        variations([s.LC() for s in seq]),
    )

for name,S in families.items():
    T = sorted(S)
    byfield = {p:subset_ranks(T,p) for p in (2,3)}
    def mask(U):
        return sum(1 << T.index(t) for t in U)
    other = D7 if name != "C" else relabel(D7,"1","2")
    for p,rk in byfield.items():
        for copy in (D,other):
            m = mask(copy)
            assert rk[m] == (9 if p == 2 else 10)
            assert all(rk[m ^ mask({t})] == 9 for t in copy)
        if name in ("A","B"):
            sphere = D ^ other
            m = mask(sphere)
            assert len(sphere) == 10 and rk[m] == 9
            assert all(rk[m ^ mask({t})] == 9 for t in sphere)
    for delete in (None,"123","146"):
        n = len(T)-int(delete is not None)
        idx = np.arange(1 << n,dtype=np.int32)
        if delete is not None:
            low = (1 << T.index(delete))-1
            idx = (idx & low) | ((idx & ~low) << 1)
        diff = np.count_nonzero(byfield[2][idx] != byfield[3][idx])
        print(name,delete,"n",n,"subsets with field-dependent rank",diff,flush=True)
        for p in (2,3):
            rk = byfield[p][idx]
            H,nflats = chow(rk)
            d,V = sturm(H)
            print(" ",p,"rank",int(rk[-1]),"flats",nflats,"sfdeg",d,
                  "V(-inf,0,+inf)",V,"H ascending through middle",H[:(len(H)+1)//2],
                  flush=True)
            if V[0]-V[2] < d or V[1] > V[2]:
                print("CANDIDATE",T,delete,p,H,d,V,flush=True)
```
