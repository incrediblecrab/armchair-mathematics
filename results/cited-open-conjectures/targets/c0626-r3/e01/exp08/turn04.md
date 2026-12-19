```python
from collections import Counter

import numpy as np

# Doubled circulant bases over F_3: two copies each of e_i and
# f_i = sum_j c_j e_(i+j), plus three unrestricted appended terms.
# At r=3^a the circulant is a basis iff sum(c_j) != 0 mod 3,
# since X^r-1=(X-1)^r. Shift columns to normalize c_0 != 0.
def scan(r):
    N, mask = 3**r, (1 << r)-1
    Y = np.arange(N)
    p = np.zeros(N, dtype=np.uint16)
    q = np.zeros_like(p)
    for i in range(r):
        digit = Y // 3**i % 3
        p |= (digit == 1).astype(np.uint16) << i
        q |= (digit == 2).astype(np.uint16) << i
    pc = np.array([i.bit_count() for i in range(mask+1)], dtype=np.uint8)
    ylen = pc[p] + 2*pc[q]
    yones = pc[p]
    def rotate(x, i):
        return ((x << i) & mask) | (x >> (r-i))
    shifts = []
    for i in range(r):
        a,b = rotate(p,i), rotate(q,i)
        shifts.append((a,b,mask^(a|b)))
    hist, failures = Counter(), []
    smallest, largest = None, None

    def visit(c, u, v):
        # y_i counts copies of f_i. The counts x_i of e_i are then
        # uniquely forced in {0,1,2}. Masks u,v encode x=-c*y.
        nonlocal smallest, largest
        b = len(c)-1
        if c[-1] and sum(c)%3:
            L = ylen + pc[u] + 2*pc[v]
            base = L == 2*r+3
            pump = L == 2*r
            # The last b trits of y determine all pending residues.
            # Equal suffixes allow these cyclic walks to be concatenated.
            stride = 3**(r-b)
            ok = bool(np.any(base.reshape(-1,stride).any(axis=1) &
                             pump.reshape(-1,stride).any(axis=1)))
            cnt = int(np.left_shift(np.int64(1), (yones[base]+pc[u[base]]).astype(np.int64)).sum())
            hist[b, bool(cnt), ok] += 1
            if not ok:
                failures.append((c,cnt))
            if cnt:
                pair = (cnt,c)
                if smallest is None or pair < smallest: smallest = pair
                if largest is None or pair > largest: largest = pair
        if b+1 == r:
            return
        a,d,z = shifts[b+1]
        w = mask^(u|v)
        visit(c+(0,), u, v)
        # Coordinatewise ternary addition in two bitplanes, adding -c_j X^j y.
        visit(c+(1,), (w&d)|(u&z)|(v&a), (w&a)|(v&z)|(u&d))
        visit(c+(2,), (w&a)|(u&z)|(v&d), (w&d)|(v&z)|(u&a))

    visit((1,), q, p)
    visit((2,), p, q)
    print("rank",r,"stencils",sum(hist.values()),
          "histogram (width, positive base count, compatible base/pump):",sorted(hist.items()))
    print("minimum and maximum positive indexed base counts, with stencil:",smallest,largest)
    print("unresolved by pump:",len(failures),"first 20:",failures[:20])
    # For c=-1 the base alone has even length, but all three appended
    # terms can be used: selecting two locals per site realizes ANY sum.
    print("c=-1: indexed two-local choices by coordinate residue:",
          [sum((1,2,1)[x]*(1,2,1)[y] for x in range(3) for y in range(3)
               if x+y==2 and (x-y)%3==h) for h in range(3)])

for r in (3,9):
    scan(r)
```
