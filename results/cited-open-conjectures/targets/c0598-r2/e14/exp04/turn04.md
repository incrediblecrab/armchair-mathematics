```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, deque

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def norm(v):
    a = next(x % 3 for x in v if x % 3)
    return tuple(a*x % 3 for x in v)

def experiment(d):
    P = [v for v in product(range(3), repeat=d) if any(v) and norm(v) == v]
    idx = {v:i for i,v in enumerate(P)}
    n = len(P)
    F = (1 << n) - 1
    B = sum(1 << i for i,v in enumerate(P) if v.count(0) == d-1)
    H = [sum(1 << j for j,y in enumerate(P) if
             sum(a*b for a,b in zip(x,y)) % 3 == 0) for x in P]
    planes = H if d == 4 else sorted({a & b for a,b in combinations(H,2)})
    assert all(U.bit_count() == 13 for U in planes)

    @lru_cache(None)
    def dual(S):
        T = 0
        for i,h in enumerate(H):
            D = S & h
            if D.bit_count() < d-1:
                continue
            U = F
            for j in bits(D):
                U &= H[j]
                if U == 1 << i:
                    T |= U
                    break
        return T

    def close(S):
        while True:
            T = dual(S)
            U = dual(T)
            assert not S & ~U
            if U == S:
                return S
            S = U

    gens = []
    for k in range(d):
        g = []
        for v in P:
            w = list(v)
            if k == d-1:
                w[0] = -w[0]
            else:
                w[k],w[k+1] = w[k+1],w[k]
            g.append(idx[norm(w)])
        tabs = []
        for i in range(0,n,8):
            tab = [0]
            for j in g[i:i+8]:
                tab += [x | 1 << j for x in tab]
            tabs.append(tab)
        gens.append(tabs)

    def orbit(s):
        Q = [s]
        seen = {s}
        for u in Q:
            digits = u.to_bytes((n+7)//8,'little')
            for g in gens:
                v = sum(t[a] for t,a in zip(g,digits))
                if v not in seen:
                    seen.add(v)
                    Q.append(v)
        return seen

    def assignments(A,X):
        V = list(bits(X))
        m = len(V)
        result = Counter()
        f = [-1]*m
        # X=dual(A): if f(x) vanishes at x, extend f(x) to a basis
        # of x^perp using A. Its owners dominate, since x is occupied.
        domains = [A & ~H[x] for x in V]
        def assign(D,free):
            if free:
                i = min(bits(free), key=lambda j:D[j].bit_count())
                rest = free ^ (1 << i)
                for a in bits(D[i]):
                    E = D.copy()
                    for j in bits(rest):
                        E[j] &= ~(1 << a)
                        E[j] &= H[V[i]] if H[a] >> V[j] & 1 else ~H[V[i]]
                        if not E[j]:
                            break
                    else:
                        f[i] = a
                        assign(E,rest)
                return
            assert len(set(f)) == m
            N = [sum(1 << j for j,v in enumerate(V) if not H[a] >> v & 1)
                 for a in f]
            assert all(N[i] >> i & 1 for i in range(m))
            assert all((N[i] >> j & 1) == (N[j] >> i & 1)
                       for i,j in combinations(range(m),2))
            full = (1 << m)-1
            for cops in combinations(range(m),d-1):
                dominated = 0
                for j in cops:
                    dominated |= N[j]
                assert dominated != full
            remaining = full
            components = []
            while remaining:
                R = remaining & -remaining
                while True:
                    T = R
                    for j in bits(R):
                        T |= N[j]
                    if T == R:
                        break
                    R = T
                components.append(R.bit_count())
                remaining &= ~R
            result[tuple(sorted(components))] += 1
        assign(domains,(1<<m)-1)
        return result

    seen_closed = {B}
    seen_seeds = set()
    Q = deque([(B,1)])
    closures = Counter()
    plane_obstructed = Counter()
    total = Counter()
    component_types = Counter()
    attempts = 0
    while Q:
        A,w = Q.popleft()
        X = dual(A)
        assert dual(X) == A
        m = A.bit_count()
        closures[m,0] += 1
        closures[m,1] += w
        if X.bit_count() != m:
            print("unequal point/normal counts:",d,m,X.bit_count(),w)
        elif any(not U & ~X for U in planes):
            # The order-13 restriction calculation already excluded every
            # reciprocal assignment with all diagonal evaluations nonzero.
            plane_obstructed[m] += w
        else:
            counts = assignments(A,X)
            total[m] += w*sum(counts.values())
            for typ,c in counts.items():
                component_types[typ] += w*c
        for i in bits(F ^ A):
            R = A | 1 << i
            if R in seen_closed or R in seen_seeds:
                continue
            seen_seeds.update(orbit(R))
            attempts += 1
            C = close(R)
            if C not in seen_closed:
                O = orbit(C)
                seen_closed.update(O)
                Q.append((C,len(O)))
    print("d, ambient rays, projective planes, augmentation orbits:",
          d,n,len(planes),attempts)
    print("size: (closed-set orbits, labeled sets containing basis,"
          " labeled sets excluded by plane, labeled undominated assignments)",
          {m:(closures[m,0],closures[m,1],plane_obstructed[m],total[m])
           for m in sorted({i for i,j in closures})})
    print("component orders of all undominated assignments (weighted):",
          dict(sorted(component_types.items())))
    print("connected undominated assignments:",
          sum(c for t,c in component_types.items() if len(t)==1),flush=True)

experiment(4)
experiment(5)
```
