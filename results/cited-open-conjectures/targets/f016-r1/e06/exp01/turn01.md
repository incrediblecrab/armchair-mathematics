```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

@cache
def trace_poly(N, r, B, X):
    # Exponent of each binomial 1-q^j in det(I-g q^N) E_g(q).
    e = Counter()
    e[N] += 1
    e[r] -= 1
    for j, (b, x) in enumerate(zip(B, X), 1):
        e[r*j] += b
        e[N*j] += x - b
        e[j] -= x
    p = [1]
    for j, n in e.items():
        for _ in range(max(n, 0)):
            old = len(p)
            p.extend([0]*j)
            for i in range(old-1, -1, -1):
                p[i+j] -= p[i]
    for j, n in e.items():
        for _ in range(max(-n, 0)):
            assert len(p) > j
            for i in range(j, len(p)):
                p[i] += p[i-j]
            assert not any(p[-j:]), ("nonzero division remainder", N, r, B, X, j)
            del p[-j:]
    assert p == p[::-1] and p[0] == 1
    return tuple(p)

def experiment(name):
    if name == "Q8":
        n, N = 8, 4
        # Element a+4b represents i^a j^b.
        def mul(x, y):
            a, b, c, d = x%4, x//4, y%4, y//4
            return (a + (-1)**b*c + 2*b*d)%4 + 4*((b+d)%2)
        reps = (0, 2, 1, 4, 5)
        rows = [(f"lin{u}{v}", (1, 1, 2*(-1)**u, 2*(-1)**v, 2*(-1)**(u+v)))
                for u,v in product(range(2), repeat=2)]
        rows += [("dim2", (2,-2,0,0,0))]
        sample_K, sample_L = frozenset(range(4)), frozenset({0})
    else:
        n, N = 27, 3
        # Element 9a+3b+c represents the upper entries (a,b,c)=(12,23,13).
        def mul(x, y):
            a,b,c = x//9, x//3%3, x%3
            d,e,f = y//9, y//3%3, y%3
            return 9*((a+d)%3) + 3*((b+e)%3) + (c+f+a*e)%3
        lines = ((1,0),(0,1),(1,1),(1,2))
        reps = (0,1) + tuple(9*a+3*b for a,b in lines)
        # Sum conjugate character values over each rational conjugacy class.
        rows = [(f"lin{u}{v}", (1,2) + tuple(6 if (u*a+v*b)%3 == 0 else -3
                                                 for a,b in lines))
                for u,v in product(range(3), repeat=2)]
        rows += [(s,(3,-3,0,0,0,0)) for s in ("dim3_z","dim3_zbar")]
        sample_K = frozenset(9*a+c for a,c in product(range(3), repeat=2))
        sample_L = frozenset((0,9,18))

    tab = [[mul(x,y) for y in range(n)] for x in range(n)]
    def closure(gens):
        seen, queue = {0}, [0]
        for x in queue:
            for g in gens:
                y = tab[x][g]
                if y not in seen:
                    seen.add(y)
                    queue.append(y)
        return frozenset(seen)

    one = frozenset({0})
    seen, subs = {one}, [one]
    for K in subs:
        for x in range(n):
            if x not in K:
                L = closure((*K,x))
                if L not in seen:
                    seen.add(L)
                    subs.append(L)
    subs.sort(key=lambda H:(len(H), sorted(H)))
    assert Counter(map(len,subs)) == (
        {1:1,2:1,4:3,8:1} if n == 8 else {1:1,3:13,9:4,27:1})

    @cache
    def cycles(L):
        cosets = sorted({tuple(sorted(tab[x][l] for l in L)) for x in range(n)})
        pos = {x:i for i,C in enumerate(cosets) for x in C}
        result = []
        for g in reps:
            perm = [pos[tab[g][C[0]]] for C in cosets]
            used, c = set(), [0]*N
            for i in range(len(perm)):
                if i not in used:
                    j, length = i, 0
                    while j not in used:
                        used.add(j)
                        length += 1
                        j = perm[j]
                    assert j == i and N%length == 0
                    c[length-1] += 1
            result.append(tuple(c))
        return tuple(result)

    @cache
    def analyze(r, B, X):
        T = tuple(trace_poly(N,r,b,x) for b,x in zip(B,X))
        D = N*(X[0][0]-B[0][0]+1)-r
        assert all(len(p) == D+1 for p in T)
        lo, interior, first, zeros = None, None, [], 0
        for label, weights in rows:
            vals = []
            for k, traces in enumerate(zip(*T)):
                num = sum(w*t for w,t in zip(weights,traces))
                v, rem = divmod(num,n)
                assert rem == 0, (name,r,label,k,num)
                vals.append(v)
                if lo is None or v < lo[0]:
                    lo = (v,k,label)
                if N < k < D-N:
                    zeros += (v == 0)
                    if interior is None or v < interior[0]:
                        interior = (v,k,label)
            first.append(vals[N+1])
        witness = tuple(p[lo[1]] for p in T) if lo[0] < 0 else None
        return D,lo,interior,zeros,tuple(p[N+1] for p in T),tuple(first),witness

    by_order = defaultdict(Counter)
    by_r = defaultdict(Counter)
    best = {}
    negative = []
    sample = None
    for K in subs[:-1]:
        assert all(tab[x][y] == tab[y][x] for x in K for y in K)
        Ls = [L for L in subs if L <= K]
        sizes = [len(K)//len(L) for L in Ls]
        B, orbit_types = cycles(K), [cycles(L) for L in Ls]

        def multisets(i, left, prefix):
            if i == len(Ls):
                if left <= 10:
                    yield 12-left, prefix
                return
            for m in range(left//sizes[i]+1):
                yield from multisets(i+1,left-m*sizes[i],prefix+(m,))

        for r, counts in multisets(0,12,()):
            stats = by_order[len(K)]
            stats["all"] += 1
            parts = [(m,O) for m,O in zip(counts,orbit_types) if m]
            X = tuple(tuple(sum(m*O[h][j] for m,O in parts) for j in range(N))
                      for h in range(len(reps)))
            if any(x[0] == X[0][0] for x in X[1:]):
                continue
            assert X[0][0] == r*B[0][0]
            desc = (tuple(sorted(K)), tuple((tuple(sorted(L)),m)
                                            for L,m in zip(Ls,counts) if m))
            D,lo,inside,z,ts,ms,witness = analyze(r,B,X)
            stats["faithful"] += 1
            stats["irrep_degree_pairs"] += (D+1)*len(rows)
            by_r[r]["faithful"] += 1
            if N%r:
                stats["r_not_dividing_N"] += 1
                by_r[r]["interior_zero_pairs"] += z
                if r not in best or inside[0] < best[r][0]:
                    best[r] = (*inside,desc)
            if lo[0] < 0:
                stats["negative_cases"] += 1
                if len(negative) < 3:
                    negative.append((r,desc,lo,witness))
            if K == sample_K and {L:m for L,m in zip(Ls,counts) if m} == {K:1,sample_L:1}:
                sample = (r,desc,D,N+1,ts,ms)

    print(name, "representatives", reps, "irreps", [s for s,_ in rows])
    print("by |K|:", {s:dict(v) for s,v in sorted(by_order.items())})
    print("faithful cases by r:", [by_r[r]["faithful"] for r in range(2,13)])
    print("distinct (r,block cycles,vertex cycles):",analyze.cache_info().currsize)
    print("r not dividing N: (r, minimum over N<k<D-N, k, irrep, number of zeros):",
          [(r,*v[:3],by_r[r]["interior_zero_pairs"]) for r,v in sorted(best.items())])
    if best:
        r = min(best,key=lambda r:best[r][0])
        print("smallest interior witness (r, multiplicity, k, irrep, (K, orbit stabilizers/counts)):",
              (r,*best[r]))
    print("sample (r, construction, degree, k, class traces, multiplicities):",sample)
    print("negative witnesses:",negative)

experiment("Q8")
experiment("UT3")
```
