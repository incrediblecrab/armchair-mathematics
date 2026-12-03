```python
from collections import Counter
from math import isqrt

# Stress the previously uncertified Gray regime: keep the cube edges
# incident to selected Hamming-syndrome classes, except that rim edges
# are represented by their gaps, not duplicated as chords.
def fixture(m, t):
    K = 1 << m
    D = K-1
    N = 1 << D
    basis = [1 << j for j in range(m)]
    B = {0, *basis}
    for v in range(K):
        if len(B) == t:
            break
        B.add(v)
    assert len(B) == t
    # Assign the nonzero syndromes bijectively to Gray bit directions.
    # The last m consecutive label differences span the syndrome space.
    tail = [K-1] + [(K-1)^a for a in basis]
    special = set(tail)
    lab = [a for a in range(1,K) if a not in special] + tail
    assert len(set(lab)) == D
    def syn(x):
        y = 0
        while x:
            u = x & -x
            y ^= lab[u.bit_length()-1]
            x -= u
        return y

    # Every mark sees bit 0 and one other direction b on the Gray rim.
    # Count low marks according to z = number of high rim neighbors.
    low = Counter()
    def endpoints(y,b):
        for s in (y,y^lab[b]):
            if s not in B:
                low[int((s^lab[0]) in B)+int((s^lab[b]) in B)] += 1
    left = {s^lab[0] for s in B} - B
    for b in range(1,D):
        # Non-wrap rim crossings in direction b occur just before the
        # positions k=(2j+1)*2^b. Free upper binary bits i contribute
        # lab[i]^lab[i-1] to the Gray syndrome.
        if b <= D-m-1:
            right = {s^lab[b] for s in B} - B
            z2 = len(left & right)
            z1 = len(left)+len(right)-2*z2
            mult = 1 << (D-b-m)
            for z,c in enumerate((K-t-z1-z2,z1,z2)):
                low[z] += mult*c
        else:
            for j in range(1 << (D-b-1)):
                k = (2*j+1) << b
                endpoints(syn(k^(k>>1)),b)
    endpoints(0,D-1)  # cyclic wrap
    H = t*(N//K)
    assert sum(low.values()) == N-H

    # Exact edge-degree-product histogram when every gap is length 2.
    hist = Counter({2*D:2*H})
    lh = 0
    for z,c in low.items():
        d = t+2-z
        hist[2*d] += 2*c
        hist[D*d] += (t-z)*c
        lh += (t-z)*c
    hh2 = H*(D-2)-lh
    assert hh2 >= 0 and hh2%2 == 0
    hist[D*D] += hh2//2
    hist = +hist

    if D <= 15:
        gray = [i^(i>>1) for i in range(N)]
        rim = {tuple(sorted((gray[i-1],gray[i]))) for i in range(N)}
        high = [syn(x) in B for x in range(N)]
        chords = [(x,y) for x in range(N) for j in range(D)
                  if (y := x^(1<<j)) > x and (high[x] or high[y])
                  and (x,y) not in rim]
        deg = [2]*N
        for x,y in chords:
            deg[x] += 1
            deg[y] += 1
        direct = Counter(deg[x]*deg[y] for x,y in chords)
        for x,y in rim:
            direct[2*deg[x]] += 1
            direct[2*deg[y]] += 1
        assert hist == direct

    # EXACT center witness, without relying on a leaf count.
    # For every non-basis direction j, use the three flips a, j^a, j
    # where a is its lowest set bit. Starting at syndrome 0 this visits
    # 0,a,j,0: every traversed cube edge has a selected endpoint.
    # The resulting kernel vectors have distinct leading coordinates j
    # (coordinates here ordered by label), so form a kernel basis.
    pivots = []
    for j in range(1,K):
        a = j & -j
        if a != j:
            b = j^a
            assert a in B and 0 < a < j and 0 < b < j and a^b^j == 0
            pivots.append(j)
    assert len(set(pivots)) == D-m
    # Any syndrome-zero mark is reached with <=3(D-m) flips; one more
    # reaches any prescribed mark. When gaps are capped at 2 each flip
    # costs <=2, and one more step reaches any gap interior.
    h = 6*(D-m)+3

    # Arbitrary gaps: a BFS tree of the capped graph has diameter <=2h.
    # Each extra subdivision extends a tree edge or adds a pendant leaf
    # on a non-tree edge, increasing tree diameter by at most one.
    # Thus rad <= h+ceil(E/2), E=sum max(0,L-2). In the original graph
    # each gap pays >=1/D plus its (2,2) interior weights, so R>=N/D+E/2.
    # Both bounds still hold if any missing cube chords are added.
    if D >= 15:
        assert N > D*h

    Q = 10**15
    lower = sum(c*isqrt(Q*Q//p) for p,c in hist.items())
    upper = lower+sum(hist.values())
    scale = 10**9
    lo = lower*scale//(Q*N)
    hi = (upper*scale+Q*N-1)//(Q*N)
    print("m,D,t =", (m,D,t), "; all-long R/N in", (lo,hi), "/10^9;",
          "capped-gap root eccentricity <=",h,
          "; arbitrary-gap rejection by N/D > h:", N > D*h)
    if m == 5:
        print("  exact all-long histogram (degree product: multiplicity):",dict(hist))
    if m == 13:
        # In the all-long graph every rim interior needs an internal
        # marked neighbor in ANY spanning tree (otherwise its component
        # has <=3 vertices). Each mark covers just two interiors.
        # Consequently k <= 2N-N/2 = 3N/2. Test whether S exceeds even
        # this UPPER bound on k, not merely our earlier lower bounds.
        assert 4*upper < Q*N
        print("  S/N >= ",2*scale-2*hi,"/10^9 > 3/2 >= k/N;",
              "even an optimal leaf-count rejection cannot work here.")

for m,t in [(3,4),(4,6),(5,8),(7,16),(9,32),(11,64),(13,128)]:
    fixture(m,t)
```
