```python
from collections import Counter
from itertools import combinations
from math import comb

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

def test(q, m, L):
    v = q*q + q + 1
    n = v*m
    if comb(v, 2)*(m+1)**2 <= 2**(m*q):
        return
    assert 0 in L and len(L) == q+1
    assert sorted((a-b) % v for a in L for b in L if a != b) == list(range(1, v))
    B = tuple(x for x in range(n) if x % v in L and x != 0)
    H = 1 << (m*q*q)
    target = 1 << (n-len(B))
    assert target == 2*H
    V = (1 << v)-1
    line = [sum(1 << ((r+a) % v) for a in L) for r in range(v)]
    off = [line[r] ^ (1 << r) for r in range(v)]
    heavy = (1 << m)-m-1
    nonempty = (1 << m)-1

    # E: residues admitting every lift; J: residues admitting one labeled lift.
    # w[E,J] is the multiplicity for EACH fixed choice of labels on J.
    w = Counter()
    pair_mass = {}
    for r, s in combinations(range(v), 2):
        pair = (1 << r) | (1 << s)
        allowed = V & ~(off[r] | off[s])
        gross = 0
        for A in submasks(allowed):  # support of the nonempty hole fibers
            possible = sum(1 << i for i in range(v) if not (off[i] & A))
            E = possible & ~A
            C = possible & A
            forced = pair & C
            base = nonempty ** (A & ~C).bit_count()
            for optional in submasks(C & ~forced):
                J = forced | optional
                weight = base * heavy ** (C ^ J).bit_count()
                if not weight:
                    continue
                gross += weight * m**J.bit_count()
                R = E | J
                assert R & pair == pair
                if R & ((1 << (s+1))-1) == pair:  # first actual witness pair
                    w[E, J] += weight
        expect = (m+1)**(allowed & pair).bit_count() << (m*(v-(line[r] | line[s]).bit_count()))
        assert gross == expect
        pair_mass[r, s] = gross

    multi = Counter()
    used_empty = [0]*v
    used_label = [0]*v
    for (E, J), weight in w.items():
        mass = weight*m**J.bit_count()
        multi[E | J] += mass
        for r in range(v):
            if E >> r & 1:
                used_empty[r] += mass
            if J >> r & 1:
                used_label[r] += mass//m
    assert sum(comb(R.bit_count(), 2)*mass for R, mass in multi.items()) == sum(pair_mass.values())
    assert len(set(used_empty)) == len(set(used_label)) == 1

    for r in range(v):
        assert used_empty[r] <= H and used_label[r] <= H
        w[1 << r, 0] = H-used_empty[r]
        w[0, 1 << r] = H-used_label[r]
    assert sum((E | J).bit_count()*weight*m**J.bit_count()
               for (E, J), weight in w.items()) == v*(m+1)*H

    # A pure one-lift mask forces a star. Without one, a pure all-lifts
    # mask at r forces all holes to witness r, and any singleton there
    # must come from the enumerated multi-residue mass.
    pure_cap = H + m*used_label[0] if m > 1 else target

    # If all holes are multi-residue, anchor at minimum residue count.
    # Ignoring lift disagreements only enlarges its compatible pool.
    def rep(R):
        return min(((R << i) | (R >> (v-i))) & V for i in range(v))
    pools = {}
    for P in {rep(R) for R in multi}:
        k = P.bit_count()
        pool = sum(mass for R, mass in multi.items() if R & P and R.bit_count() >= k)
        pools[k] = max(pools.get(k, (0, 0)), (pool, P))
    multi_cap = max(pool for pool, P in pools.values())
    upper = max(target, pure_cap, multi_cap)
    by_k = Counter()
    for R, mass in multi.items():
        by_k[R.bit_count()] += mass
    print(f"q={q} m={m} n={n} |B|={len(B)} target={target}"
          f" pure_cap={pure_cap} multi_cap={multi_cap}"
          f" {'EXACT OPTIMUM '+str(target) if upper == target else 'unresolved upper '+str(upper)}")
    if (q, m) == (3, 3):
        print("B =", B)
        print("one-residue weights: full fiber of lifts, specified single lift =",
              H-used_empty[0], H-used_label[0])
        print("distinct positive witness masks =",
              sum(m**J.bit_count() for (E, J), weight in w.items() if weight))
        print("gross pair mass : number of pairs =", sorted(Counter(pair_mass.values()).items()))
        print("multi-residue mass =", sum(multi.values()), "by residue count =", sorted(by_k.items()))
        print("max anchor pool by residue count (k,weight,residue bitmask) =",
              [(k, *pools[k]) for k in sorted(pools)])

for q, L, sizes in [(3, (0,1,3,9), (3,2,1)), (2, (0,1,3), (4,3,2,1))]:
    for m in sizes:
        test(q, m, L)
```
