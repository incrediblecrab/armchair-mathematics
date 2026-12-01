```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
import numpy as np

def direction(x, y, q):
    return y * pow(x, -1, q) % q if x else (q if y else -1)

def geometry(q):
    pts = [((0,) * i + (1,) + tail)
           for i in range(4) for tail in product(range(q), repeat=3-i)]
    index = {p: i for i, p in enumerate(pts)}
    P = np.array(pts, dtype=np.int64)
    on_plane = (P @ P.T) % q == 0  # Planes indexed by their normal.
    lines, plane_ids = [], []
    for i, j in combinations(range(4), 2):
        free = [(h, k) for h, pivot in enumerate((i, j))
                for k in range(pivot+1, 4) if k != j]
        for vals in product(range(q), repeat=len(free)):
            u, v = [0]*4, [0]*4
            u[i] = v[j] = 1
            for (h, k), z in zip(free, vals):
                (u, v)[h][k] = z
            ui, vi = index[tuple(u)], index[tuple(v)]
            lines.append([index[tuple((a+s*b) % q for a,b in zip(u,v))]
                          for s in range(q)] + [vi])
            plane_ids.append(np.flatnonzero(on_plane[ui] & on_plane[vi]))
    lines = np.array(lines)
    plane_ids = np.array(plane_ids)
    assert lines.shape == plane_ids.shape == ((q*q+1)*(q*q+q+1), q+1)
    assert len({tuple(sorted(row)) for row in lines}) == len(lines)
    dirs = [(direction(a,b,q), direction(c,d,q)) for a,b,c,d in pts]
    skew = np.array([a >= 0 and b >= 0 for a,b in dirs])[lines].all(axis=1)
    slopes = [(1,s) for s in range(q)] + [(0,1)]
    pgl = [tuple(direction((a*x+b*y)%q, (c*x+d*y)%q, q) for x,y in slopes)
           for a,b,c,d in pts if (a*d-b*c)%q]
    assert len(set(pgl)) == q*(q*q-1)
    return on_plane, lines, plane_ids, dirs, skew, pgl

def representatives(q, pgl):
    reps = []
    for s in range(2,q+1):
        choices = [(q, *range(s-1))]
        if (q,s) == (7,4):
            choices += [(q,0,1,3)]
        seen = set()
        for A in choices:
            orbit = {frozenset(g[i] for i in A) for g in pgl}
            assert seen.isdisjoint(orbit)
            seen.update(orbit)
            reps.append(A)
        assert len(seen) == comb(q+1,s)
    return reps

def projected(q, geo, A, B):
    on_plane, lines, plane_ids, dirs, skew, pgl = geo
    keep = np.array([a in A and b in B for a,b in dirs])
    n = int(keep.sum())
    assert n == (q-1)*len(A)*len(B)
    lp = keep[lines].sum(axis=1)
    assert sum(comb(int(s),2) for s in lp) == comb(n,2)
    assert Counter(map(int,lp[skew])) == {
        j:(q-1)*v for j,v in Counter(sum(g[i] in B for i in A) for g in pgl).items()}
    good = lp >= 2
    hp = on_plane[keep].sum(axis=0)
    hl = np.bincount(plane_ids[good].ravel(), minlength=len(hp))
    planes = hl >= 2  # Two distinct spanned lines in a plane span it.
    assert planes.sum() >= 2
    alpha = list(map(int, [1, n, good.sum(), lp[good].sum(), planes.sum(),
                           hp[planes].sum(), hl[planes].sum(),
                           (lp[good] * planes[plane_ids[good]].sum(axis=1)).sum()]))

    # A separate incidence representation, grouped by the lower interval of W.
    dims, proper = [1], [{}]
    point = 0
    line_type = {}
    ltot = Counter()
    in_plane = [Counter() for _ in hp]
    for li in np.flatnonzero(good):
        s = int(lp[li])
        if s not in line_type:
            line_type[s] = len(dims)
            dims.append(2)
            proper.append({point:s})
        j = line_type[s]
        ltot[j] += 1
        for pi in plane_ids[li]:
            in_plane[pi][j] += 1
    plane_type, ptot = {}, Counter()
    for pi in np.flatnonzero(planes):
        children = {point:int(hp[pi]), **in_plane[pi]}
        signature = tuple(sorted(children.items()))
        if signature not in plane_type:
            plane_type[signature] = len(dims)
            dims.append(3)
            proper.append(children)
        ptot[plane_type[signature]] += 1
    dims.append(4)
    proper.append({point:n, **ltot, **ptot})
    return alpha, dims, proper

def gauss(d,e,q):
    if e == 0 or e == d:
        return 1
    assert (d,e) == (2,1)
    return q+1

def by_flags(q, k, alpha):
    r = 4+k
    full = (1 << (r-1))-1
    def chains(mask, w, d, proj):
        if not mask:
            return alpha[proj]
        h = mask.bit_length()
        rem = mask ^ (1 << (h-1))
        ans = 0
        for e in range(d+1):
            s = h-e
            if 1 <= s <= w:
                proj2 = proj | (1 << (s-1)) if s < 4 else proj
                ans += (gauss(d,e,q)*q**((d-e)*s)
                        * chains(rem,s,e,proj2))
        return ans
    beta = [chains(mask,4,k,0) for mask in range(full+1)]
    for i in range(r-1):
        for mask in range(full+1):
            if mask & (1<<i):
                beta[mask] -= beta[mask ^ (1<<i)]
    assert min(beta) >= 0
    gamma = [0,0,0]
    for S in range(1 << (r-2)):
        if not (S & (S<<1)):
            gamma[S.bit_count()] += beta[full ^ S]
    return tuple(gamma)

def by_augmented(q, k, dims, proper):
    F = {}
    for i,w in enumerate(dims):
        for d in range(k+1):
            n = w+d
            children = [(n, 1, [1])]  # Unique bottom.
            for j,m in [*proper[i].items(), (i,1)]:
                for e in range(d+1):
                    gap = n-dims[j]-e
                    if gap:
                        mult = m * gauss(d,e,q) * q**((d-e)*dims[j])
                        children.append((gap,mult,F[j,e]))
            f = [0]*(n+1)
            for gap,m,child in children:
                v = -(-1)**gap*m
                for h,z in enumerate(child):
                    for shift in range(gap+1):
                        f[h+shift] += v*z
            F[i,d] = f
    # children and f here refer to the full flat.
    H = f.copy()
    for gap,m,child in children:
        for h,z in enumerate(child):
            H[h+gap] += (-1)**gap*m*z
    assert H.pop() == 0
    return tuple(H)

def expand(r, gamma):
    H = [0]*r
    for j,z in enumerate(gamma):
        d = r-1-2*j
        for h in range(d+1):
            H[j+h] += z*comb(d,h)
    return tuple(H)

rows = []
for q in (3,5,7):
    geo = geometry(q)
    reps = representatives(q,geo[-1])
    for A,B in combinations_with_replacement(reps,2):
        alpha,dims,proper = projected(q,geo,A,B)
        for r in (5,6):
            gamma = by_flags(q,r-4,alpha)
            H = by_augmented(q,r-4,dims,proper)
            assert H == expand(r,gamma)
            a,b,c = gamma
            assert min(gamma) > 0
            delta = b*b-4*a*c
            row = (Fraction(4*a*c,b*b), r,q,A,B,gamma,delta,H)
            rows.append(row)
            if delta < 0:
                print("HIT (ratio,r,q,A,B,gamma,delta,H ascending)", row)
    for r in (5,6):
        group = [z for z in rows if z[1:3] == (r,q)]
        best = max(z[0] for z in group)
        print("r,q,count,max,sets:",r,q,len(group),best,
              [(z[3],z[4]) for z in group if z[0] == best],flush=True)

assert len(rows) == 82
best = max(z[0] for z in rows)
print("GLOBAL MAX (infinity encoded by q):",*[z for z in rows if z[0] == best])
print("positive/zero/negative discriminants:",
      [sum((z[6]>0)-(z[6]<0) == s for z in rows) for s in (1,0,-1)])
pairs = {(r,q,A,B):v for v,r,q,A,B,*_ in rows}
print("rank-6 ratio exceeds rank-5 ratio:",
      sum(pairs[6,q,A,B]>v for (r,q,A,B),v in pairs.items() if r==5),"/ 41")
for z in rows:
    if z[1:3] == (6,7) and len(z[3]) == len(z[4]) == 4:
        print("size-four pair and gamma:",z[3:6])
```
