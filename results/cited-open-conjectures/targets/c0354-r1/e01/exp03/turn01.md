```python
from itertools import combinations
from math import comb
import numpy as np

n, t = 62, 12
full, cx, cy = 127, 7, 120

def katona_count(m):
    h = m - (m - t) % 2
    return (1 << (m - h)) * sum(comb(h, k) for k in range((h + t) // 2, h + 1))

products = {x: katona_count(x) * katona_count(n-x) for x in range(t, n-t+1)}
P = max(products.values())
splits = [x for x in products if products[x] == P and (x-t) % 2 == 0]
print("Optimal product size:", P, "admissible ordered splits:", [(x, n-x) for x in splits])

def orbit(m):
    return tuple(sorted({((m << k) | (m >> (7-k))) & full for k in range(7)}))

def points(m):
    return tuple(k for k in range(7) if m & (1 << k))

orbits = {m: orbit(m) for m in range(128) if m.bit_count() in (3, 4) and m == min(orbit(m))}
assert len(orbits) == 10 and all(len(o) == 7 for o in orbits.values())
one = {r: np.array([min((m & c).bit_count() for m in o) for c in range(128)])
       for r, o in orbits.items()}
zero = {r: np.array([min((full ^ (m | c)).bit_count() for m in o) for c in range(128)])
        for r, o in orbits.items()}
core = {(r, s): (min(int(one[r][c]) for c in o), min(int(zero[r][c]) for c in o))
        for r in orbits for s, o in orbits.items()}

def describe(k):
    r, i, j = k
    return (points(r), i, j)

for x in splits:
    y = n-x
    U, V = x-3, y-4
    a, b = (x+t)//2, (y-t)//2
    print("\nX,Y:", (x,y), "bulk sizes:", (U,V), "a,b:", (a,b),
          "product factors:", (katona_count(x),katona_count(y)))

    profiles = [(c,u,v) for c in range(128)
                for u in range(max(0, a-(c & cx).bit_count()), U+1)
                for v in range(min(V, b-(c & cy).bit_count())+1)]
    c, u, v = np.array(profiles, dtype=np.int16).T
    weights = np.array([comb(U,h)*comb(V,k) for _,h,k in profiles], dtype=np.int64)
    assert int(weights.sum()) == P

    def minima(k, l):
        r,i,j = k
        s,h,z = l
        f,g = core[r,s]
        return (f + max(0,i+h-U) + max(0,j+z-V),
                g + max(0,U-i-h) + max(0,V-j-z))

    records = {}
    tested = valid = 0
    for r,o in orbits.items():
        co, cz = one[r][c], zero[r][c]
        for i in range(max(0,a-4), min(U,a+1)+1):
            for j in range(max(0,b-5), min(V,b+1)+1):
                k = (r,i,j)
                tested += 1
                if min(minima(k,k)) < t:
                    continue
                valid += 1
                outside = sum(i+(m & cx).bit_count() < a or j+(m & cy).bit_count() > b
                              for m in o)
                added = outside * comb(U,i) * comb(V,j)
                bad = ((co + np.maximum(0,i+u-U) + np.maximum(0,j+v-V) < t) |
                       (cz + np.maximum(0,U-i-u) + np.maximum(0,V-j-v) < t))
                displaced = int(weights[bad].sum())
                if added:
                    records[k] = (added-displaced, added, displaced, bad)
                else:
                    assert displaced == 0

    order = sorted(records, key=lambda k: (-records[k][0], k))
    print("Tested, internally valid, nontrivial:", tested, valid, len(order))
    print("Best single per orbit: (representative,i,j), (net,added,displaced), (min ones,min zeros)")
    for r in orbits:
        k = next((k for k in order if k[0] == r), None)
        if k is not None:
            print(describe(k), records[k][:3], minima(k,k))
    best = order[0]
    cutoff = records[order[min(24,len(order))-1]][0]
    extended = [k for k in order if records[k][0] >= cutoff]
    print("Best single:", describe(best), records[best][:3],
          "retained:", P-records[best][2], "final size:", P+records[best][0])
    print("Top-24 tie break: ascending (integer mask,i,j); including cutoff ties gives", len(extended))

    top = set(order[:24])
    pairs = []
    for k,l in combinations(extended,2):
        cross = minima(k,l)
        if min(cross) < t:
            continue
        _, A, D, bad = records[k]
        _, B, E, other = records[l]
        # Distinct seeds have disjoint additions; displaced profiles need not be disjoint.
        displaced = int(weights[bad | other].sum())
        pairs.append((A+B-displaced,k,l,A+B,displaced,D+E-displaced,cross))
    for label, rows in [("top 24", [z for z in pairs if z[1] in top and z[2] in top]),
                        ("including cutoff ties", pairs)]:
        if label == "including cutoff ties" and len(extended) == len(top):
            continue
        print(label, "compatible pairs:", len(rows))
        if rows:
            net,k,l,added,displaced,shared,cross = min(rows, key=lambda z: (-z[0],z[1],z[2]))
            print("Best pair:", describe(k), describe(l), "individual (net,added,displaced):",
                  records[k][:3], records[l][:3], "cross minima:", cross)
            print("Pair added, displaced, shared displacement, net:", added, displaced, shared, net,
                  "retained:", P-displaced, "final size:", P+net)
```
