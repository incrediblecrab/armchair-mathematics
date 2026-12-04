```python
from itertools import product
from collections import Counter

# Centered coordinates for the p=2 survivors: u and v carry the two
# long level sets, and the remaining lines are v=u and v=-u.
# Any symmetric off-center levels can be straightened to ±1,...,±k
# by applying the same increasing odd piecewise-linear map to u and v.
def feasible(ul, uh, vl, vh, diag1, diag2):
    # Eliminate v, then intersect strict bounds on 2*u.
    lo = [] if vl is None else [(0, vl)]
    hi = [] if vh is None else else_dummy(vh)
    (lo if diag1 else hi).append((1, 0))
    (lo if diag2 else hi).append((-1, 0))
    L = None if ul is None else 2*ul
    H = None if uh is None else 2*uh
    for s, c in lo:
        for r, d in hi:
            if s == r:
                if c >= d:
                    return False
            else:
                z, rem = divmod(2*(d-c), s-r)
                assert rem == 0
                if s < r:
                    L = z if L is None else max(L, z)
                else:
                    H = z if H is None else min(H, z)
    return L is None or H is None or L < H

def else_dummy(v):
    return [(0, v)]

def gaps(V):
    return zip([None]+V, V+[None])

def lattice(M, b):
    masks = sorted((b ^ h for h in M), key=lambda h: (h.bit_count(), h))
    up = [sum(1 << j for j,v in enumerate(masks) if u & v == u)
          for u in masks]
    for i, f in enumerate(up):
        for j in range(i):
            both = f & up[j]
            first = (both & -both).bit_length()-1
            if both != up[first]:
                return False
    return True

def test(k, center):
    levels = sorted(i for i in range(-k,k+1) if i)
    U = sorted(levels + ([0] if center=="u" else []))
    V = sorted(levels + ([0] if center=="v" else []))
    a, b = len(U), len(V)
    def mask(i,j,d,e):
        return ((1<<i)-1) | (((1<<j)-1)<<a) | ((d+2*e)<<(a+b))
    side = {mask(i,j,d,e)
            for i,(ul,uh) in enumerate(gaps(U))
            for j,(vl,vh) in enumerate(gaps(V))
            for d,e in product((0,1), repeat=2)
            if feasible(ul,uh,vl,vh,d,e)}
    full = (1 << (a+b+3))-1
    cells = side | {full^h for h in side}
    Q = Counter(i+j for i in range(a+2) for j in range(b+2))
    P = Q + Counter({i+1:v for i,v in Q.items()})
    assert len(cells) == 2*len(side) == sum(P.values())
    ext = set()
    for x,y in product((-2,-1,1,2), repeat=2):
        if abs(x)!=abs(y):
            u,v = (k+1)*x,(k+1)*y
            ext.add(mask(sum(h<u for h in U),sum(h<v for h in V),
                         int(v>u),int(v>-u)))
    assert len(ext)==8 and ext<=side and 0 in ext
    matches, one, good = set(),set(),set()
    for base in side:
        single = Counter((base^h).bit_count() for h in side)
        poly = single + Counter({full.bit_count()-i:v for i,v in single.items()})
        if poly == P:
            matches.add(base)
            if single == Q:
                one.add(base)
            if lattice(cells,base):
                good.add(base)
    return (len(side),len(matches),len(one),len(good),
            len(good & one & ext),int(0 in good & one))

print("k; per center choice (neither, u only, v only): "
      "(antipodal bases, full matches, one-sided matches, lattice full matches, "
      "exterior one-sided lattice matches, zero mask is one-sided lattice)")
for k in range(1,9):
    print(k, *(test(k,c) for c in ("neither","u","v")), flush=True)
```
