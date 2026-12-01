```python
from itertools import combinations
from math import gcd, comb
from collections import Counter
import numpy as np
import sympy as sp

T = {123, 124, 135, 146, 156, 236, 245, 256, 345, 346}
U = {f + (f % 10 == 6) for f in T}
C = [123, 245, 345]
base = sorted((T | U | {125}) - set(C))
faces = base + [100*i + 67 for i in range(1, 6)]
b = len(base)
assert b == 13 and len(T & U) == 5
edges = {e:i for i,e in enumerate(combinations(range(1,8), 2))}

def boundary(f):
    i,j,k = map(int, str(f))
    return {edges[j,k]:1, edges[i,k]:-1, edges[i,j]:1}

def rank_table(field):
    B = {}
    if field == "F2":
        def col(f):
            return sum(1 << i for i in boundary(f))
        def insert(v):
            while v:
                p = v.bit_length()-1
                if p not in B:
                    B[p] = v
                    return p
                v ^= B[p]
    else:
        col = boundary
        def insert(v):
            while v:
                p = max(v)
                if p not in B:
                    g = gcd(*v.values()) * (1 if v[p] > 0 else -1)
                    B[p] = {i:x//g for i,x in v.items()}
                    return p
                w = B[p]
                a, c = w[p], v[p]
                z = {i:a*x for i,x in v.items()}
                for i,x in w.items():
                    y = z.get(i,0) - c*x
                    if y:
                        z[i] = y
                    else:
                        z.pop(i, None)
                v = z
    for f in C:
        assert insert(col(f)) is not None
    cols = list(map(col, faces))
    ranks = np.full(1 << len(cols), -1, dtype=np.int8)
    def visit(first, mask, bridges):
        ranks[mask] = len(B) - len(C)
        for i in range(first, len(cols)):
            if i >= b and bridges == 3:
                break
            p = insert(cols[i])
            visit(i+1, mask | (1 << i), bridges + (i >= b))
            if p is not None:
                del B[p]
    visit(0,0,0)
    for plane in (T,U):
        s = sum(1 << faces.index(f) for f in plane-set(C))
        assert ranks[s] == (6 if field == "F2" else 7)
    return ranks.reshape(-1,1 << b)

def dual_chow(ranks):
    N = len(ranks)
    n = N.bit_length()-1
    r = int(ranks[-1])
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        rr = ranks.reshape(-1,2,1 << i)
        flat.reshape(-1,2,1 << i)[:,0,:] &= rr[:,0,:] < rr[:,1,:]
    levels = [np.flatnonzero(flat & (ranks == k)) for k in range(r+1)]
    assert levels[0].tolist() == [0] and levels[-1].tolist() == [N-1]

    # A_w = (-1)^rk(w) F*_[0,w]. For a rank-k target let S=sum_{u<w} A_u.
    # By 4.6 and symmetry of F*, (1-x)A_w = x^(k+1) S(1/x) - S(x).
    A = np.zeros((r+1,N), dtype=np.int64)
    A[0,0] = 1
    for k in range(1,r+1):
        ids = levels[k]
        Z = A[:k].copy()
        bound = int(np.abs(Z).max()) * N
        assert (2*k+4)*bound < 2**63
        for i in range(n):
            v = Z.reshape(k,-1,2,1 << i)
            v[:,:,1,:] += v[:,:,0,:]
        S = np.zeros((k+2,len(ids)), dtype=np.int64)
        S[:k] = Z[:,ids]
        V = np.cumsum((S[::-1] - S)[:-1], axis=0)
        assert np.array_equal(V, V[::-1])
        A[:k+1,ids] = V
    sign = (-1)**r
    xH = [sign*int(v) for v in (V + S[:-1])[:,0]]
    assert xH[0] == 0
    H = xH[1:]

    # Check the other expression in 4.7 and the spanning-subset Mobius checksum.
    alt = [0]*(r+1)
    for j,ids in enumerate(levels):
        for i,z in enumerate(A[:j+1,ids].sum(axis=1)):
            alt[r-j+i] += sign*int(z)
    assert alt == H+[0] and H == H[::-1]
    assert H[0] == sign*sum((-1)**int(s).bit_count() for s in np.flatnonzero(ranks == r))
    rem = H.copy()
    G = []
    for i in range((r-1)//2+1):
        g = rem[i]
        G.append(g)
        for j in range(r-2*i):
            rem[i+j] -= g*comb(r-1-2*i,j)
    assert not any(rem) and G[0] > 0 and min(G) >= 0
    return tuple(H), tuple(G), int(flat.sum())

t = sp.Symbol("t")
def variations(signs):
    s = [sp.sign(x) for x in signs if x != 0]
    return sum(a != b for a,b in zip(s,s[1:]))

def certify(G):
    P = sp.Poly.from_list(list(reversed(G)),t,domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    vm = variations([f.LC()*(-1)**f.degree() for f in seq])
    vz = variations([f.TC() for f in seq])
    ints = P.intervals(eps=sp.Rational(1,10**10))
    return P.degree(), Q.degree(), vm, vz, ints

def name(m):
    return ''.join(str(i+1) for i in range(5) if m >> i & 1) or '-'

masks = sorted((m for m in range(32) if m.bit_count() <= 3),key=lambda m:(m.bit_count(),m))
data, cache = {}, {}
for field in ("F2","Q"):
    master = rank_table(field)
    for m in masks:
        rows = [s for s in range(32) if s & m == s]
        rk = master[rows].ravel()
        r = int(rk[-1])
        assert rk.min() == 0 and r == 11 + bool(m)
        H,G,nf = dual_chow(rk)
        if G not in cache:
            cache[G] = certify(G)
        deg,sfd,vm,vz,ints = cache[G]
        if vm-vz != sfd:
            print("COUNTEREXAMPLE", field,name(m),"rank",r,"H",H,"G",G,
                  "square-free degree",sfd,"Sturm",vm,vz,flush=True)
        data[field,m] = H,G,nf
    print(field, "finished", flush=True)

print("Sturm histogram (rank,degree,sqfree degree,Vminus,Vzero):",
      Counter((len(H),*cache[G][:4]) for H,G,nf in data.values()))
for field in ("F2","Q"):
    for k in range(4):
        ds = [data[field,m] for m in masks if m.bit_count()==k]
        print(field, k, "distinct", len({G for H,G,nf in ds}),
              "flats range", (min(z[2] for z in ds),max(z[2] for z in ds)))
    print(field, "empty H,G,flat count:", data[field,0])
print("Matched G: Q strictly larger in every coefficient:",
      sum(all(a>b for a,b in zip(data["Q",m][1],data["F2",m][1])) for m in masks),"/26")

ratios, bands = {}, {}
for (field,m),(H,G,nf) in data.items():
    deg,sfd,vm,vz,ints = cache[G]
    if vm-vz != sfd:
        continue
    mags = [(-hi,-lo) for (lo,hi),mult in reversed(ints) for _ in range(mult)]
    assert all(lo > 0 for lo,hi in mags)
    gaps = [(v[0]/u[1],v[1]/u[0],i) for i,(u,v) in enumerate(zip(mags,mags[1:]))]
    ratios[field,m] = (min(z[0] for z in gaps),min(z[1] for z in gaps))
    bands[field,m] = mags
    if ratios[field,m][0] <= sp.Rational(11,10):
        print("Close or borderline",field,name(m),"magnitude intervals",mags,"H,G",H,G)

if len(ratios)==52:
    for field in ("F2","Q"):
        ms = sorted(masks,key=lambda m:ratios[field,m][0])
        m = ms[0]
        lo = ratios[field,m][0]
        hi = min(ratios[field,v][1] for v in masks)
        print(field,"global min adjacent ratio bracket /100000:",
              int(sp.floor(lo*100000)),int(sp.ceiling(hi*100000)),
              "lowest lower-bound mask",name(m),"G",data[field,m][1])
    print("Matched closest-ratio comparisons (Q smaller,F2 smaller,undecided):",
          Counter("Q" if ratios["Q",m][1]<ratios["F2",m][0] else
                  "F2" if ratios["F2",m][1]<ratios["Q",m][0] else "undecided" for m in masks))
    for group in ([0],masks[1:],masks):
        intervals = [bands[field,m] for m in group for field in ("F2","Q")]
        span = [(min(z[i][0] for z in intervals),max(z[i][1] for z in intervals))
                for i in range(len(intervals[0]))]
        print("Common root-magnitude bands, outward rounded in millionths, masks",len(group),":",
              [(int(sp.floor(a*10**6)),int(sp.ceiling(b*10**6))) for a,b in span])
```
