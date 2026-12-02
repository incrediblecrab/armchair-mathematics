```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from fractions import Fraction
from math import gcd

def prim(v):
    g = gcd(*v)
    assert g
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

axes = ((1,0,0), (0,1,0), (0,0,1))
perms = list(permutations(range(4)))
ij4 = list(combinations(range(4), 2))
charts = sorted(
    (h for h in combinations_with_replacement(range(-6, 7), 4)
     if gcd(*h) == 1 and h >= tuple(-x for x in reversed(h))),
    key=lambda h: (max(map(abs, h)), sum(map(abs, h)), h)
)
print("primitive chart orbits before incidence exclusions:", len(charts))

for k, deletions in [(3, (0, 2)), (4, (1,))]:
    P = [(a,b,c,k-a-b-c) for a in range(k+1) for b in range(k+1-a)
         for c in range(k+1-a-b)]
    n = len(P)
    pos = {p:i for i,p in enumerate(P)}
    actions = [tuple(pos[tuple(p[j] for j in s)] for p in P) for s in perms]
    full = (1 << n) - 1
    masks = [(D, sum(1 << i for i in D)) for d in deletions
             for D in combinations(range(n), d)]

    lines = {}
    for i, j in combinations(range(n), 2):
        p, q = P[i], P[j]
        key = prim(tuple(p[a]*q[b]-p[b]*q[a] for a,b in ij4))
        if key not in lines:
            lines[key] = [i, j, 0]
        lines[key][2] |= (1 << i) | (1 << j)
    print("k, full lattice points, distinct projective secants:", k, n, len(lines))

    orbit_cache, stats, best, examples = {}, {}, {}, {}
    for h in charts:
        hp = [dot(h,p) for p in P]
        zero = sum(1 << i for i,v in enumerate(hp) if v == 0)
        if zero.bit_count() > max(deletions):
            continue
        neg = tuple(-x for x in h)
        stab = tuple(s for s,pi in enumerate(perms)
                     if tuple(h[j] for j in pi) in (h,neg))
        if stab not in orbit_cache:
            reps = []
            for D, mask in masks:
                orbit = {sum(1 << actions[s][i] for i in D) for s in stab}
                if mask == min(orbit):
                    reps.append((D, mask, len(orbit)))
            orbit_cache[stab] = reps
        valid = [(D,m,o) for D,m,o in orbit_cache[stab] if zero & ~m == 0]
        if not valid:
            continue

        # On h.x=1, forgetting coordinate pivot is an affine isomorphism to R^3.
        pivot = next(i for i,v in enumerate(h) if v)
        Q = [p[:pivot]+p[pivot+1:] for p in P]
        index, line_data = {}, []
        for i,j,M in lines.values():
            if hp[i] == hp[j] == 0:
                assert M & ~zero == 0
                continue
            x = prim(tuple(hp[i]*b-hp[j]*a for a,b in zip(Q[i],Q[j])))
            t = index.setdefault(x,len(index))
            line_data.append((M,t))
        xs = list(index)
        for D,mask,orbit_size in valid:
            keep = full ^ mask
            N = n-len(D)
            loss = [0]*len(xs)
            for M,t in line_data:
                w = (M & keep).bit_count()-1
                if w > 0:
                    loss[t] += w
            odd = sum(w % 2 for w in loss)
            single = loss.count(1)
            key = (len(D), "standard" if len(set(h)) == 1 else "tilted")
            C = stats.setdefault(key,Counter())
            mult = (24 // len(stab))*orbit_size
            C["orbits"] += 1
            C["labelled"] += mult
            C["no_single_orbits"] += (single == 0)
            C["no_single_labelled"] += mult*(single == 0)
            C["min_single"] = min(C.get("min_single",single),single)
            pts = tuple(P[i] for i in D)

            def levels(u):
                return len({Fraction(dot(u,Q[i]), hp[i]) for i in range(n)
                            if keep >> i & 1})

            if key not in best or odd < best[key][0]:
                active = [(x,w) for x,w in zip(xs,loss) if w]
                witness = None
                if odd:
                    w,x = min((w,x) for x,w in active if w % 2)
                    a = next(cross(x,e) for e in axes if any(cross(x,e)))
                    b = cross(x,a)
                    for t in range(len(active)+1):
                        u = prim(tuple(v+t*z for v,z in zip(a,b)))
                        if all(y == x or dot(u,y) for y,_ in active):
                            break
                    else:
                        raise AssertionError("failed to isolate secant")
                    assert levels(u) == N-w
                    witness = (x,u,N-w)
                best[key] = (odd,h,pts,pivot,len(active),witness)
            if odd:
                continue

            C["secant_pass_orbits"] += 1
            C["secant_pass_labelled"] += mult
            active = [x for x,w in zip(xs,loss) if w]
            normals = {prim(cross(x,y)) for x,y in combinations(active,2)}
            exceptional = Counter(levels(u) for u in normals)
            if any(m % 2 for m in exceptional):
                continue
            C["all_even_orbits"] += 1
            C["all_even_labelled"] += mult
            if key not in examples:
                examples[key] = (h,pts,pivot,N,
                                 dict(sorted(Counter(N-w for w in loss if w).items())),
                                 dict(sorted(exceptional.items())))

    for key in sorted(stats):
        C = stats[key]
        print("k, deletions, chart:",k,*key)
        print({s:C[s] for s in ("orbits","labelled","no_single_orbits",
              "no_single_labelled","min_single","secant_pass_orbits",
              "secant_pass_labelled","all_even_orbits","all_even_labelled")})
        print("min odd secant directions, h, deleted points, omitted coordinate (0-based),"
              " active directions, (secant direction, normal, direct m):",best[key])
        if key in examples:
            print("COUNTEREXAMPLE h, deletions, omitted coordinate, generic m,"
                  " secant m histogram, exceptional m histogram:",examples[key])
```
