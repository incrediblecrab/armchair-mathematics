```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
import numpy as np

p = 998244353

def search(L, S):
    n = 2*L - 2 + S
    half = n//2
    kids, size, leaves, unary, aut, preorder = [], [], [], [], [], []
    bysize = [[] for _ in range(half+1)]

    def symmetry(K):
        return prod(aut[u] for u in K) * prod(factorial(v) for v in Counter(K).values())

    def add_branch(K):
        s = int(len(K) == 1) + sum(unary[u] for u in K)
        if s > S:
            return
        m = 1 + sum(size[u] for u in K)
        bysize[m].append(len(kids))
        aut.append(symmetry(K))
        kids.append(K)
        size.append(m)
        unary.append(s)
        leaves.append(sum(leaves[u] for u in K) if K else 1)
        preorder.append((m,) + sum((preorder[u] for u in K), ()))

    add_branch(())
    for m in range(2, half+1):
        for u in bysize[m-1]:
            add_branch((u,))
        for i in range(1, (m-1)//2+1):
            for u, v in product(bysize[i], bysize[m-1-i]):
                if u <= v:
                    add_branch((u,v))

    roots, codes = [], []
    labelled = 0
    for degree in (2,3):
        for ns in combinations_with_replacement(range(1, (n-1)//2+1), degree):
            if sum(ns) != n-1:
                continue
            for K in product(*(bysize[i] for i in ns)):
                if K != tuple(sorted(K)) or sum(leaves[u] for u in K) != L:
                    continue
                assert int(degree == 2) + sum(unary[u] for u in K) == S
                roots.append(K)
                codes.append(("V", K))
                labelled += factorial(n)//symmetry(K)
    if n % 2 == 0:
        for u, v in combinations_with_replacement(bysize[half], 2):
            if leaves[u] + leaves[v] != L:
                continue
            assert unary[u] + unary[v] == S
            roots.append(kids[u] + (v,))
            codes.append(("E", (u,v)))
            labelled += factorial(n)//(aut[u]*aut[v]*(1 + int(u == v)))
    assert len(set(codes)) == len(roots)
    assert labelled == factorial(n)*factorial(n-2)//(
        factorial(L)*factorial(S)*factorial(L-2)*2**(L-2))
    print("order, leaves, subdivisions, unlabelled, labelled:",
          n, L, S, len(roots), labelled, flush=True)

    @cache
    def branch_code(u):
        return "(" + "".join(sorted(branch_code(v) for v in kids[u])) + ")"

    def code(i):
        tag, K = codes[i]
        return tag + "(" + "".join(sorted(branch_code(v) for v in K)) + ")"

    def stable(q):
        h = [pow(1-pow(q,j,p), -1, p) for j in range(1,n+1)]
        G = []
        @cache
        def factors(K):
            if not K:
                return (1,)
            a, b = factors(K[:-1]), G[K[-1]]
            c = [0]*(len(a)+len(b)-1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    c[i+j] += x*y
            return tuple(x % p for x in c)
        for K in kids:
            f = factors(K)  # F(z) = z*f(z)
            P = sum(x*y for x,y in zip(f,h)) % p
            G.append((P,) + tuple(-x % p for x in f))
        @cache
        def moment(u):
            return tuple(sum(x*y for x,y in zip(G[u], h[i:])) % p
                         for i in range(n-size[u]))
        return [sum(x*y for x,y in zip(factors(K[:-1]), moment(K[-1]))) % p
                for K in roots]

    v3, v9 = stable(3), stable(9)
    buckets = defaultdict(list)
    for i, v in enumerate(v3):
        buckets[v].append(i)
    ties3 = [pair for g in buckets.values() for pair in combinations(g,2)]
    ties39 = [(i,j) for i,j in ties3 if v9[i] == v9[j]]
    print("stable distinct at 3, at 9, at (3,9); tied pairs at 3, at both; "
          "product squared q=9 differences over q=3 ties:",
          len(buckets), len(set(v9)), len(set(zip(v3,v9))), len(ties3), len(ties39),
          prod((v9[i]-v9[j])**2 % p for i,j in ties3) % p, flush=True)

    if ties39:
        # Pack exact coefficients in base B. No coefficient through degree d
        # can exceed the number of weak compositions of d into n parts.
        d = comb(n,2)
        bits = comb(d+n-1,n-1).bit_length()
        mask = (1 << (bits*(d+1))) - 1
        digit = (1 << bits) - 1
        @cache
        def exact(K):
            children = [exact(kids[u]) for u in K]
            vals = []
            for c in range(d+1):
                a = 1
                for total, row in children:
                    a = a*(total-row[c]) & mask
                vals.append((a << (bits*c)) & mask)
            return sum(vals) & mask, vals
        for i,j in ties39:
            a, b = exact(roots[i])[0], exact(roots[j])[0]
            diff = [((a >> (bits*k)) & digit) - ((b >> (bits*k)) & digit)
                    for k in range(d+1)]
            for s in range(1,n+1):
                for k in range(d,s-1,-1):
                    diff[k] -= diff[k-s]
            nz = [(k,x) for k,x in enumerate(diff) if x]
            assert code(i) != code(j)
            print("joint tie:", code(i), code(j), "cleared polynomial degree bound", d,
                  "first nonzero integer term (None = identically zero):",
                  next(iter(nz),None), flush=True)

    # In preorder, a cut at i detaches the interval [i,i+subtree_size).
    D = np.array([sum((preorder[u] for u in K), ()) for K in roots], dtype=np.int16)
    parts, tables = {}, {}
    for r in (2,3,4):
        parts[r] = [t for t in combinations_with_replacement(range(1,n+1),r)
                    if sum(t) == n]
        table = np.full((n+1,)*r, -1, dtype=np.int16)
        for j,t in enumerate(parts[r]):
            for perm in set(permutations(t)):
                table[perm] = j
        tables[r] = table

    def hist(rows, cuts):
        r = cuts+1
        width = len(parts[r])
        pos = np.array(list(combinations(range(n-1),cuts)), dtype=np.intp).T
        out = np.empty((len(rows),width), dtype=np.int16)
        for start in range(0,len(rows),96):
            ds = D[rows[start:start+96]]
            x = ds[:,pos[0]]
            if cuts == 1:
                bins = tables[r][x,n-x]
            elif cuts == 2:
                i,j = pos
                y = ds[:,j]
                a = x - ((j-i)<x)*y
                bins = tables[r][a,y,n-a-y]
            else:
                i,j,k = pos
                y,z = ds[:,j], ds[:,k]
                ij,ik,jk = (j-i)<x, (k-i)<x, (k-j)<y
                a = x - ij*y - (ik & ~jk)*z
                b = y - jk*z
                bins = tables[r][a,b,z,n-a-b-z]
            assert bins.min() >= 0
            idx = bins + width*np.arange(len(ds), dtype=np.intp)[:,None]
            counts = np.bincount(idx.ravel(), minlength=len(ds)*width).reshape(-1,width)
            assert np.all(counts.sum(axis=1) == comb(n-1,cuts))
            out[start:start+len(ds)] = counts
        return out

    ids = np.arange(len(roots))
    low = np.concatenate((hist(ids,1),hist(ids,2)), axis=1)
    groups = defaultdict(list)
    for i,row in enumerate(low):
        groups[row.tobytes()].append(i)
    multi = [g for g in groups.values() if len(g)>1]
    rows = [i for g in multi for i in g]
    H = hist(rows,3)
    print("distinct (1,2)-cut histograms; nonsingleton groups, trees, pairs:",
          len(groups), len(multi), len(rows), sum(comb(len(g),2) for g in multi))

    targets = {}
    for a in ([3] if n == 21 else range(1,(n//3+1)//2)):
        b = n//3-a
        ts = [tuple(sorted(t)) for t in
              ((a,a,2*b,a+b), (b,b,2*a,a+b), (a,b,2*a,2*b))]
        # Verify the rational identity by exact common-denominator multiplication.
        common = Counter(ts[0]) | Counter(ts[1]) | Counter(ts[2])
        numerator = Counter()
        for t,sign in zip(ts,(1,1,-2)):
            pol = [1]
            for j in (common-Counter(t)).elements():
                pol = [x-y for x,y in zip(pol+[0]*j,[0]*j+pol)]
            for k,x in enumerate(pol):
                numerator[k] += sign*x
        assert not any(numerator.values())
        targets[a,b] = tuple(parts[4].index(t) for t in ts)

    exact_hits, projected, best_off = Counter(), Counter(), {}
    equal3 = offset = 0
    for g in multi:
        for u,v in combinations(range(offset,offset+len(g)),2):
            diff = H[u]-H[v]
            support = np.count_nonzero(diff)
            if support == 0:
                equal3 += 1
                continue
            for ab,(A,B,C) in targets.items():
                m = int(diff[A])
                if m and diff[B] == m and diff[C] == -2*m:
                    projected[ab] += 1
                    best_off[ab] = min(best_off.get(ab,support-3), support-3)
                    if support == 3:
                        exact_hits[ab] += 1
                        if exact_hits[ab] == 1:
                            i,j = rows[u],rows[v]
                            print("first target hit:", ab, "multiplier", m,
                                  "codes", code(i), code(j), "stable residues",
                                  (v3[i],v9[i]), (v3[j],v9[j]))
        offset += len(g)
    print("pairs identical through three cuts:", equal3)
    print("(a,b): (right differences on three bins, minimum extra unequal bins, "
          "right differences with zero elsewhere):",
          {ab:(projected[ab],best_off.get(ab),exact_hits[ab]) for ab in targets},
          flush=True)

for L,S in ((10,3),(12,2),(13,3)):
    search(L,S)
```
