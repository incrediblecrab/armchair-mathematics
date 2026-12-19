```python
from itertools import permutations, product
from math import gcd, prod

def certify(m, R, s, p, q0):
    blocks = [{(r+t) % m for r in R} for t in range(m)]
    punct = [(p+t) % m for t in range(m)]
    C = blocks[0] & blocks[s]
    l, r = (s, 0) if punct[s] in C else (0, s)
    u, v = punct[l], punct[r]
    A, E = sorted(blocks[l]-C), sorted(blocks[r]-C)
    assert v not in C
    shared_cap = u in C

    # Construct a bijection on actual holes, not just profiles.
    # Complement every ordinary shared row. Copy ordinary exterior
    # rows according to f:A->E. When both caps are exterior, copy cap to cap.
    # When u is shared, a=f^{-1}(v) is unrestricted. For X_a small,
    # (Y_u,Y_v)=(swap(X_u),X_a), where swap exchanges {} and {0}
    # and fixes other small sets. For X_a large, use (~X_u,~X_a).
    # These two cases map bijectively to Y_u small and large, respectively.
    for images in permutations(E):
        f = dict(zip(A, images))
        if not shared_cap and f[u] != v:
            continue
        a = A[images.index(v)] if shared_cap else None
        ordinary = [i for i in A if i != a]
        types = []
        valid = True
        for bits in product(range(2), repeat=len(ordinary)):
            live = {i for i, b in zip(ordinary, bits) if b}
            for z in (range(4) if shared_cap else [0]):
                # z = empty, nonempty small, nonfull large, full at a.
                if not live and not z:
                    continue  # exactly the common holes
                support = C | live | {f[i] for i in live}
                full = C - ({u} if shared_cap else set())
                if shared_cap:
                    # Even when X_a is small, swap guarantees X_u U Y_u != {}.
                    if z:
                        support.add(a)
                    if z in (1, 2):
                        support.add(v)
                    if z >= 2:
                        full.add(u)
                if any(support <= block and pt not in full
                       for block, pt in zip(blocks, punct)):
                    valid = False
                    break
                types.append((live, z))
            if not valid:
                break
        if valid:
            break
    else:
        raise AssertionError("no uniformly conflicting bijection")

    print("m,s,p =", (m,s,p), "branch orientation =", (l,r),
          "shared =", sorted(C), "exterior map =", f, "special row =", a,
          "shifts covering shared rows =", [i for i,b in enumerate(blocks) if C <= b],
          "exclusive support types certified for every odd q >= 3 =", len(types))
    for q in range(q0, 16, 2):
        if gcd(m,q) != 1:
            continue
        Q, H = 1 << q, 1 << (q-1)
        common = 1 << (q*len(C)-int(shared_cap))
        matched = common * sum(
            prod((H if i == u else Q)-1 for i in live)
            * ((1,H-1,H-1,1)[z] if shared_cap else 1)
            for live, z in types)
        principal = 1 << (len(R)*q-1)
        assert matched == principal-common
        print("  q, common, disjoint actual conflicts, optimum =",
              (q, common, matched, common+matched))

for args in [(13,[0,1,3,4,6,7],3,7,3),
             (11,[0,1,3,4,6],1,6,5),
             (13,[0,1,3,4,6,8,10],1,0,5)]:
    certify(*args)
```
