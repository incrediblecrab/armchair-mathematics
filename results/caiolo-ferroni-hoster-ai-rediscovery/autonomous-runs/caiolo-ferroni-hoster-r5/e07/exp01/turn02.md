```python
from itertools import combinations
from functools import cache, reduce
from math import comb, gcd
import numpy as np
import sympy as sp

# Independent check: construct the zeta matrix by testing flatness with
# the cyclic-flat rank oracle, then take both defining incidence inverses.
P = range(7)
lines = [sum(1 << i for i in s) for s in combinations(P, 3)
         if (s[0]+1) ^ (s[1]+1) == s[2]+1]
E = 127
cores = [0] + [1 << i for i in P] + lines + [E]
profile = np.indices((6,)*7, dtype=np.int16).reshape(7, -1)
full = sum((profile[i] == 5).astype(np.int16) << i for i in P)
support = sum((profile[i] > 0).astype(np.int16) << i for i in P)
extra = np.where(profile == 5, 0, profile).sum(axis=0, dtype=np.int16)
occ = np.where(profile == 5, 6, profile)
outside = {C: sum((occ[i] for i in P if not C >> i & 1),
                  np.zeros(profile.shape[1], dtype=np.int16)) for C in cores}

def prepare(mask):
    rank = dict.fromkeys(cores, 5)
    rank[0], rank[E] = 0, 12
    rank.update((C, 10 - ((mask >> j) & 1)) for j,C in enumerate(lines))
    # No proper partially occupied block has >=5 elements in a flat:
    # five elements span the block. The sentinel 5 denotes a whole block.
    r = np.minimum.reduce([outside[C] + rank[C] for C in cores])
    flat = np.ones(len(r), dtype=bool)
    for C in cores:
        wins = outside[C] + rank[C] == r
        # Increasing the size of any whole block cannot change a minimizer.
        assert not np.any(wins & ((full & ~C) != 0))
        # An absent element in any minimizing core is in the closure.
        flat &= ~wins | ((C & ~full) == 0)
    keys, records, types = {}, [], set()
    for c in np.flatnonzero(flat):
        Z, k, s = int(full[c]), int(extra[c]), int(support[c])
        assert rank[Z]+k == r[c]
        types.add((Z,k))
        dest = []
        for Y in cores:
            if s & ~Y == 0:
                key = (Y,Z,k)
                dest.append(keys.setdefault(key, len(keys)))
        records.append((tuple(map(int,profile[:,c])), dest))
    T = sorted(types, key=lambda a: (rank[a[0]]+a[1],a))
    I = {a:i for i,a in enumerate(T)}
    R = [rank[Z]+k for Z,k in T]
    assert T[0] == (0,0) and T[-1] == (E,0)
    recipe = [[] for _ in T]
    for j,(Y,k) in enumerate(T):
        for (C,Z,u),v in keys.items():
            if C == Y:
                for b in range(k+1):
                    recipe[j].append((I[Z,u+b],v,comb(k,b)))
    return records, len(keys), R, recipe

@cache
def direct_setup(m):
    return prepare(m)

def inverse_H(m, sizes):
    records, nkeys, R, recipe = direct_setup(m)
    V = [[comb(n,i) for i in range(5)]+[1] for n in sizes]
    a,b,c,d,e,f,g = V
    counts = [0]*nkeys
    for (i,j,k,l,p,q,s), dest in records:
        w = a[i]*b[j]*c[k]*d[l]*e[p]*f[q]*g[s]
        for z in dest:
            counts[z] += w
    mu, H = [], []
    for j,terms in enumerate(recipe):
        # B[i,j] counts flats of type i below one fixed flat of type j.
        B = {}
        for i,z,w in terms:
            B[i] = B.get(i,0) + w*counts[z]
        assert B[j] == 1 and all(i==j or R[i]<R[j] for i in B)
        col = {j:1}
        for k,bkj in B.items():
            if k != j:
                for i,u in mu[k].items():
                    col[i] = col.get(i,0)-u*bkj
        mu.append(col)
        if j == 0:
            H.append((1,))
            continue
        # chi^rev = mu^rev * zeta, using ordinary matrix multiplication
        # on type-summed incidence functions. All exponents are rank gaps.
        raw = {}
        for k,bkj in B.items():
            for i,u in mu[k].items():
                if i not in raw:
                    raw[i] = [0]*(R[j]-R[i]+1)
                raw[i][R[k]-R[i]] += u*bkj
        h = [0]*R[j]
        for i,v in raw.items():
            if i == j:
                continue
            assert sum(v) == 0
            sign = (-1)**(R[j]-R[i])
            q = 0
            for z,w in enumerate(v[:-1]):
                q -= sign*w  # coefficient of the sign-twisted kernel / (x-1)
                for t,u in enumerate(H[i]):
                    h[z+t] += q*u
        assert h == h[::-1]
        H.append(tuple(h))
    return H[-1]

def gamma(h):
    g = []
    for j in range(6):
        g.append(h[j]-sum(g[i]*comb(11-2*i,j-i) for i in range(j)))
    return tuple(g)

x = sp.Symbol("x")
def sturm(v):
    p = sp.Poly.from_list(list(reversed(v)), x, domain=sp.QQ).sqf_part()
    st = p.sturm()
    def variations(vals):
        s = [sp.sign(a) for a in vals if a]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (p.degree(), variations([a.LC()*(-1)**a.degree() for a in st]),
            variations([a.eval(0) for a in st]), variations([a.LC() for a in st]))

for m in [0,1,3,7,11,15,30,31,63,127]:
    sizes = (6,8,11,15,20,26,33)
    h = inverse_H(m,sizes)
    assert sturm(h) == (11,11,0,0)
    print("defining inverse: mask",m,"unequal-size check passed; |mu|",h[0],flush=True)
    direct_setup.cache_clear()

m = 15
for sizes in [(6,)*7, (11,11,11,6,6,6,6), (11,11,6,11,6,6,6),
              (11,11,11,19,6,6,6)]:
    h = inverse_H(m,sizes)
    print("defining inverse anchor",sizes,"gamma",gamma(h),
          "sqf degree and V(-inf,0,+inf)",sturm(h),flush=True)

# The first computation bounds raw multidegrees by h_i<=4 and sum h_i<=11.
# Hence a quadratic second scale adds at most 4 to the ray degree.
for name,D,ray in [
    ("collinear",11,lambda t:(6+t,6+t,6+t,6,6,6,6)),
    ("noncollinear",11,lambda t:(6+t,6+t,6,6+t,6,6,6)),
    ("collinear plus quadratic",15,lambda t:(6+t,6+t,6+t,6+t*t,6,6,6))]:
    vals = [gamma(inverse_H(m,ray(t))) for t in range(D+2)]
    diffs = []
    while vals:
        diffs.append(vals[0])
        vals = [tuple(b-a for a,b in zip(u,v)) for u,v in zip(vals,vals[1:])]
    assert not any(diffs[D+1])
    deg = max(i for i,v in enumerate(diffs) if any(v))
    content = reduce(gcd,diffs[deg])
    lead = tuple(v//content for v in diffs[deg])
    large = 10**6
    h = inverse_H(m,ray(large))
    assert gamma(h) == tuple(sum(comb(large,k)*diffs[k][i] for k in range(deg+1))
                             for i in range(6))
    print("mask",m,name,"ray degree",deg,"primitive leading gamma",lead,
          "limit gamma Sturm",sturm(lead),"H Sturm at t=10^6",sturm(h),flush=True)
```
