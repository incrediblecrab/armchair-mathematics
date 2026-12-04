```python
from fractions import Fraction as F

# Project the target-feasibility LP, not the optimum-coloring LP.
# Family: two unit m-rims, cap spokes 2t, rungs t, diagonals 3t.
# T may be nonintegral at an endpoint of a parity branch of the LP.
def endpoint(m, T, parity):
    q, b = 4*T-1, 2*T-1
    assert q.denominator == b.denominator == 1
    q, b = int(q), int(b)
    assert q % 2 == m % 2 == 1 and q <= m
    J = list(range(q)) + [0, 1]*((m-q)//2)
    lo = int(T) - ((int(T)-parity) % 2)
    # Mix offsets lo and lo+2 of the chosen parity, with mean T.
    hi_weight = 2*(T-lo)
    assert hi_weight.denominator == 1 and 0 <= hi_weight <= 4
    hi_weight = int(hi_weight)
    U, V, H = [0]*m, [0]*m, 0
    start = 0
    for h, n in ((lo, 4-hi_weight), (lo+2, hi_weight)):
        if not n:
            continue
        # Each residue is represented by n*q distinct colors;
        # n*b of them occur at both hubs.
        W = n*q
        unit = (1 << W)-1
        width = W*q
        full = (1 << width)-1
        A = sum(unit << (W*j) for j in range(0, 2*b, 2))
        rot = [(((A << (W*j)) & full) | (A >> (width-W*j))) << start
               for j in range(q)]
        H |= sum(((1 << (n*b))-1) << (start+W*j) for j in range(q))
        for i,j in enumerate(J):
            U[i] |= rot[j]
            V[i] |= rot[(j+h) % q]
        start += width

    # These are global color atoms, so their restrictions to any two bags
    # automatically give identical subset marginals on the separator.
    D = 4*q
    mass = D*b
    assert start == D*q and (H >> start) == 0
    assert H.bit_count() == mass
    for i in range(m):
        j = (i+1) % m
        assert not (U[i] & U[j] or V[i] & V[j])
        for x in (U[i], V[i]):
            assert not x >> start and x.bit_count() == mass
            assert mass - (H & x).bit_count() <= D*T
        # Test both diagonal orientations, hence in particular the two switches.
        for x,y,L in ((U[i],V[i],T), (U[i],V[j],3*T), (U[j],V[i],3*T)):
            ov = (x & y).bit_count()
            if parity == 0:
                assert 2*(mass-ov) <= D*L
            else:
                assert 2*ov <= D*(L-1)

count = integers = 0
for m in range(11, 100, 2):
    # Independent colors meet a unit rim in at most (m-1)/2 vertices.
    # m*(2T-1) <= ((m-1)/2)*(4T-1) gives this exact upper endpoint.
    upper = F(m+1, 4)
    assert m*(2*upper-1) == ((m-1)//2)*(4*upper-1)
    for parity in (0, 1):
        for T in (F(2), upper):
            endpoint(m, T, parity)
            count += 1
        # Convexity now certifies the whole interval at this parity.
        for t in range(2, (m-2)//4+1):
            if t % 2 == parity:
                assert 2 <= t <= upper
                integers += 1
    if m in (11, 13, 15, 17, 19, 21, 99):
        print(f"m={m}: both rational LP projections on T>=2 are [2,{upper}]")
print("exact endpoint witnesses checked:", count)
print("admissible integer (m,t) pairs covered:", integers)
```
