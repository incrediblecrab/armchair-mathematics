```python
from itertools import combinations
from collections import Counter
from math import gcd

def sub(v, w):
    return tuple(a-b for a,b in zip(v,w))

def oriented(v):
    return tuple(-a for a in v) if next((a for a in v if a), 1) < 0 else v

def minor(v,w,i,j):
    return v[i]*w[j]-v[j]*w[i]

def cross(v,w):
    return (minor(v,w,1,2), minor(v,w,2,0), minor(v,w,0,1))

def dot(v,w):
    return sum(a*b for a,b in zip(v,w))

def low_patterns(fs, fixed_unit):
    # Independently enumerate characters on the saturated span of one or
    # two zero relations. For the unit templates, omit spans containing
    # e_0: multiplying e_0 by a nonzero pivot minor puts it in the integer
    # span of the relations, bounding the actual modulus by that minor.
    out = {0:0}
    small_modulus = 0
    for v in fs:
        if fixed_unit and v[1:] == (0,0):
            small_modulus = max(small_modulus, abs(v[0]))
            continue
        i = next(j for j in range(3) if v[j])
        m = abs(v[i])
        line = [(h,f[i]) for h,f in enumerate(fs) if not any(cross(v,f))]
        for k in range(m):
            z = sum(1 << h for h,a in line if a*k % m == 0)
            out[z] = 1
    for v,w in combinations(fs,2):
        N = cross(v,w)
        if not any(N):
            continue
        m,i,j = min((abs(minor(v,w,i,j)),i,j)
                    for i,j in combinations(range(3),2) if minor(v,w,i,j))
        if fixed_unit and N[0] == 0:
            small_modulus = max(small_modulus, m)
            continue
        # On this plane write f = alpha*v + beta*w by Cramer's rule.
        # A character killing v,w lifts to a real linear functional
        # taking integer values k,l on v,w. Only k,l modulo m matter.
        plane = [(1 << h,minor(f,w,i,j),minor(v,f,i,j))
                 for h,f in enumerate(fs) if dot(f,N) == 0]
        for k in range(m):
            for l in range(m):
                z = sum(bit for bit,a,b in plane if (k*a+l*b) % m == 0)
                out[z] = 2
    return out, small_modulus

def submasks_in_row(row):
    L = [0]
    for b in row:
        L += [x|b for x in L]
    return L

def test_shape(name,P,fixed_unit,finite_cutoff):
    d = len(P)
    DD = sorted({sub(v,w) for v in P for w in P})
    fs = sorted({oriented(sub(v,w)) for v,w in combinations(DD,2)})
    which = {v:1 << i for i,v in enumerate(fs)}
    eq = [[which[oriented(sub(v,w))] for w in DD[:i]] for i,v in enumerate(DD)]
    collapse = sum(set(which[oriented(sub(v,w))] for v,w in combinations(P,2)))
    idx = {v:i for i,v in enumerate(DD)}
    rows = [[idx[sub(v,w)] for v in P] for w in P]
    patterns, unit_bound = low_patterns(fs,fixed_unit)
    det_bound = max(abs(dot(cross(v,w),t)) for v,w,t in combinations(fs,3))
    assert max(unit_bound,det_bound) <= finite_cutoff
    stats, peak = Counter(), Counter()
    for z,rank in patterns.items():
        if z & collapse:
            continue
        labels = []
        for i,E in enumerate(eq):
            labels.append(next((labels[j] for j,b in enumerate(E) if z & b),1 << i))
        maps = [submasks_in_row([labels[i] for i in row]) for row in rows]
        pos = {T[-1]:T for T in maps}
        blocks = list(pos)
        cnt, anchors = [d+1], []
        for h in range(1,1 << d):
            j = (h & -h).bit_length()-1
            H = maps[j][h]  # translate the anchor's first point to zero
            witnesses = tuple(b for b in blocks if H & b == H)
            r,k = len(witnesses), h.bit_count()
            cnt.append(r)
            if r >= 2 and k >= 2:
                anchors.append((witnesses,r,k))
        # Count all possible holes, not just those in a pool over threshold.
        # The singleton-only bound uses the exact size of D-D for this type.
        ub = 1 + len(set(labels))
        for witnesses,r,k in set(anchors):
            elig = [h for h,s in enumerate(cnt) if s > r or
                    (s == r and h.bit_count() <= k)]
            if len(elig)*r > ub:
                ub = max(ub, len({pos[b][h] for b in witnesses for h in elig}))
        stats[rank] += 1
        peak[rank] = max(peak[rank],ub)
        assert ub <= 1 << d, (name,z,ub)
    print(name, 'rank-3 determinant bound',det_bound,
          'unit-in-low-span modulus bound',unit_bound,
          'distinct noncollapsed types by rank',dict(sorted(stats.items())),
          'largest upper bound without uniquely placed holes by rank',
          dict(sorted(peak.items())),flush=True)

test_shape('sym6',[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)],False,64)
test_shape('run6',[(0,0,0),(1,0,0),(2,0,0),(0,1,0),(1,1,0),(0,0,1)],True,24)
test_shape('dup6',[(i,j,0) for i in (0,1,3) for j in (0,1)],True,24)
test_shape('run7',[(i,0,0) for i in range(3)]+[(0,1,j) for j in range(4)],True,48)
```
