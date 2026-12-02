```python
from collections import Counter
from itertools import combinations

def parameters(kind, n, k):
    if kind == "interval-core":
        satellites = range(2*k, (n+1)//2)
        return len(satellites)**2, (
            ((s, t), (*range(k), s), (*range(0, -k, -1), -t))
            for s in satellites for t in satellites
        )
    factors = [(m, n//m) for m in range(3, n//3+1)
               if n % m == 0 and 2*k <= n//m + 1]
    return sum(q for m, q in factors), (
        ((m, q, a), (*(m*i for i in range(k)), 1),
         (*(-m*i for i in range(k)), m*a-1))
        for m, q in factors for a in range(q)
    )

def orbit(shape, n):
    return [sum(1 << ((v+x) % n) for v in shape) for x in range(n)]

def family_size(OA, OC):
    seen = {0}
    for mask in set(OA + OC):
        sub = mask
        while sub:
            seen.add(sub)
            sub = (sub-1) & mask
    return len(seen)

def differences(X, Y, n):
    table = [0]*n
    for x in X:
        for y in Y:
            table[(x-y) % n] += 1
    return table

def search():
    print("Counts per row: parameter tuples; surviving coarse bounds;"
          " surviving exact N; surviving overlap bound; anchored containers tested")
    for kind in ("interval-core", "coset-core"):
        for k in range(0 if kind == "interval-core" else 2, 8):
            count = Counter()
            closest = None
            r = k+1
            for n in range(1, 242):
                total, params = parameters(kind, n, k)
                count["all"] += total
                if not total:
                    continue

                # If T_A-T_A=G, then for each nonzero g, D intersect (D+g)
                # contains a translate of A. Summing its size gives d(d-1).
                # The coarse N bound counts the empty set only once.
                ds = [d for d in range(2*r, min(16, n-1)+1)
                      if r*(n-1) <= d*(d-1)
                      and (1 << d) < 1 + 2*n*((1 << r)-1)]
                if not ds:
                    continue
                count["coarse"] += total
                for par, A, C in params:
                    OA, OC = orbit(A, n), orbit(C, n)
                    assert OA[0].bit_count() == OC[0].bit_count() == r
                    N = family_size(OA, OC)
                    sizes = [d for d in ds if (1 << d) < N]
                    if not sizes:
                        continue
                    count["exact_N"] += 1

                    # The same intersection must also contain a translate of C.
                    u = min((OA[0] | c).bit_count() for c in OC)
                    feasible = [d for d in sizes if u*(n-1) <= d*(d-1)]
                    if not feasible:
                        d = max(sizes)
                        record = (u*(n-1)-d*(d-1), n, par, d, N, u)
                        if closest is None or record < closest:
                            closest = record
                        continue
                    count["overlap"] += 1

                    # Padding preserves coverage. Translation lets us fix A inside D.
                    d = max(feasible)
                    rest = [v for v in range(n) if not (OA[0] >> v) & 1]
                    for extra in combinations(rest, d-r):
                        count["tested"] += 1
                        D = OA[0] | sum(1 << v for v in extra)
                        TA = [x for x, mask in enumerate(OA) if mask & D == mask]
                        TC = [x for x, mask in enumerate(OC) if mask & D == mask]
                        tables = [differences(X, Y, n) for X, Y in
                                  ((TA, TA), (TC, TC), (TA, TC))]
                        if all(min(tab) > 0 for tab in tables):
                            print("WIN", kind, "n,k,parameters =", n, k, par)
                            print("A,C =", sorted(v % n for v in A), sorted(v % n for v in C))
                            print("D =", [v for v in range(n) if (D >> v) & 1])
                            print("B =", [v for v in range(n) if not (D >> v) & 1])
                            print("TA,TC =", TA, TC, "AA,CC,AC tables =", tables)
                            print("N,2^d =", N, 1 << d)
                            return
            print(kind, k, *(count[key] for key in
                              ("all", "coarse", "exact_N", "overlap", "tested")))
            if closest is not None:
                print("  smallest overlap deficit (deficit,n,parameters,d,N,u):", closest)
    print("EXHAUSTED: no strict win in either template.")

search()
```
