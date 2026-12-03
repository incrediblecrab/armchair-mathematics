```python
from collections import defaultdict, Counter
from itertools import product, combinations

def A(k):
    return {
        -1: tuple(3*i-1 for i in range(-k, k+2)),
         0: tuple(2*i-1 for i in range(-3*k-2, 3*k+4) if i != 1),
         1: tuple(3*i+1 for i in range(-k-1, k+1)),
         2: (-1,),
    }

X = A(1)
xy = [(x,y) for y in X for x in X[y]]

# For these two projected slopes there are just two disjoint fiber pairs.
# If their minimum (or maximum) lifted slopes differ, the more extreme
# slope is attained by exactly one chord. Thus the two slope ranges must
# have the same width. All four chords below have unit y-displacement.
total = Counter()
pencils = {}
for s in (15, -16):
    pairs = [(p,q) for p in xy for q in xy
             if p[1] < q[1] and q[0]-p[0] == s*(q[1]-p[1])]
    assert len(pairs) == 2 and len(set(sum((list(e) for e in pairs), []))) == 4
    assert all(q[1]-p[1] == 1 for p,q in pairs)
    pencils[s] = pairs
    row = Counter()
    for sign, pair in zip((1,-1), pairs):
        for p in pair:
            if p[1] != -1:  # every L fiber has the single z-coordinate -1
                row[p] += sign
    total.update(row)
    print("slope", s, "fiber pairs", pairs, "width equation = 0:", dict(row))
forced_singletons = {p for p,v in total.items() if v}
assert all(total[p] < 0 for p in forced_singletons)
assert forced_singletons == {(-5,1),(4,1)}
print("sum of width equations = 0:", {p:total[p] for p in sorted(forced_singletons)})

# These half-integer slopes involve only L -> R: T_x - M_x is even.
# Their coefficient rows are identical in form at every allowed R height.
partners = {}
for h in (-7,5):
    pairs = [(l,r) for l in X[-1] for r in X[1] if r-l == h]
    assert all((-1-m) % 2 == 0 for m in X[0])
    assert len(pairs) == 2
    a,b = (r for l,r in pairs)
    partners[a], partners[b] = b,a
    print("x displacement over two layers", h, "L -> R pairs", pairs)
assert {p[0] for p in forced_singletons} | {partners[p[0]] for p in forced_singletons} == set(X[1])

def experiment(k):
    Z = {y:A(k)[1-y] for y in X}
    layers = {y:[(x,y,z) for x,z in product(X[y], Z[y])] for y in X}
    L,M,R,T = (layers[y] for y in (-1,0,1,2))
    free = M+R
    bit = {p:1<<i for i,p in enumerate(free)}
    rows = defaultdict(int)
    for fixed,variable in product(L,R):
        h,j = variable[0]-fixed[0], variable[2]-fixed[2]
        if h%2 or j%2:
            rows[h,j] ^= bit[variable]
    for variable,fixed in product(M,T):
        h,j = fixed[0]-variable[0], fixed[2]-variable[2]
        if h%2 or j%2:
            rows[h,j] ^= bit[variable]
    assert (len(L)+len(T))%2 == 0
    basis = {}
    def reduce(v):
        while v and (i:=v.bit_length()-1) in basis:
            v ^= basis[i]
        return v
    for v in [*rows.values(), (1<<len(free))-1]:
        v = reduce(v)
        if v:
            basis[v.bit_length()-1] = v

    for x,z in product(X[1],Z[1]):
        assert reduce(bit[x,1,z] ^ bit[partners[x],1,z]) == 0

    # After the necessary extreme-slope cuts, all nonempty R fibers are
    # singletons; equality of paired fibers leaves two independent heights.
    # Enforce the full prescribed z-shadow of R on every such assignment.
    required = set(Z[1])
    survivors = sum({a,b} == required for a,b in product(Z[1], repeat=2))
    assert survivors == 0

    if k == 1:
        # Exact plane-level check on the full mask before the extreme cuts.
        S = L+M+R+T
        D = max(p[2] for p in S)-min(p[2] for p in S)
        B = 5*D+1
        s = 15
        t = max(max(Z[q[1]])-min(Z[p[1]]) for p,q in pencils[s])
        u = (B,-s*B-t,1)
        m = len({sum(a*b for a,b in zip(u,p)) for p in S})
        assert m == len(S)-1
        print("k=1 full-mask witness: N, normal, m =", len(S),u,m)
    return k,len(free),len(basis),len(required),survivors

print("(k, free bits, half-displacement + size rank, required R heights, survivors)")
for k in range(1,17):
    print(experiment(k))
```
