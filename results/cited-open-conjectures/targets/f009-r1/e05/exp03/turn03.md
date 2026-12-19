```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, lcm

import networkx as nx
import sympy as sp

t = sp.symbols("t")

def cycles(p):
    seen = set()
    for x in range(len(p)):
        if x not in seen:
            row = []
            while x not in seen:
                row.append(x)
                seen.add(x)
                x = p[x]
            yield tuple(row)

def census(n, S):
    edges = [(i, n+j) for i in range(n) for j in range(n) if (j-i) % n in S]
    ei = {e:i for i,e in enumerate(edges)}
    graph = nx.Graph(edges)
    aut = sorted(tuple(a[j] for j in range(2*n))
                 for a in nx.isomorphism.GraphMatcher(graph, graph).isomorphisms_iter())
    N = len(aut)
    ix = {p:i for i,p in enumerate(aut)}
    assert aut[0] == tuple(range(2*n))
    inverse = [tuple(p.index(j) for j in range(2*n)) for p in aut]
    ep = [tuple(ei[tuple(sorted((p[i],p[j])))] for i,j in edges) for p in aut]

    @cache
    def conjs(g):
        p = aut[g]
        return tuple(ix[tuple(a[p[j]] for j in ai)] for a,ai in zip(aut,inverse))

    @cache
    def mul(a,b):
        return ix[tuple(aut[a][j] for j in aut[b])]

    M = [tuple(ei[i,n+j] for i,j in enumerate(p)) for p in permutations(range(n))
         if all((i,n+j) in ei for i,j in enumerate(p))]
    mi = {sum(1<<j for j in m):i for i,m in enumerate(M)}
    A = [tuple(mi[sum(1<<p[j] for j in m)] for m in M) for p in ep]
    fix = [sum(1<<i for i,j in enumerate(a) if i == j) for a in A]
    root = (1<<len(M))-1
    cuts = [sum(1<<i for i,m in enumerate(M) if j not in m) for j in range(len(edges))]
    faces, stack = {root}, [root]
    while stack:
        F = stack.pop()
        for c in cuts:
            z = F & c
            # A face of a 0/1 polytope has dimension >1 iff it has >=3 vertices.
            if z.bit_count() >= 3 and z not in faces:
                faces.add(z)
                stack.append(z)
    faces = sorted(faces, key=lambda F:(F.bit_count(),F))

    @cache
    def chunks(g):
        chunks_ = []
        for j in range(0,len(M),8):
            row = [0]
            for z in A[g][j:j+8]:
                row += [x | 1<<z for x in row]
            chunks_.append(row)
        return chunks_

    def stabilizes(g,F):
        x,z = F,0
        for row in chunks(g):
            z |= row[x & 255]
            x >>= 8
        return z == F

    # A cyclic group is valid iff no power stabilizes a face without fixing
    # a matching there. In a cyclic group every face stabilizer is cyclic.
    remaining = set(range(N))
    elt_classes = []
    safe = set()
    while remaining:
        g = min(remaining)
        C = set(conjs(g))
        remaining -= C
        elt_classes.append((g,C))
        if fix[g] and all(F & fix[g] or not stabilizes(g,F) for F in faces):
            safe.update(C)

    def close(gens):
        seen,stack = {0},[0]
        while stack:
            a = stack.pop()
            for b in gens:
                x = mul(a,b)
                if x not in seen:
                    seen.add(x)
                    stack.append(x)
        return frozenset(seen)

    allowed = {g for g in safe if close([g]) <= safe}
    def valid(H):
        for F in faces:
            W = F
            for g in H:
                if W & ~fix[g] and stabilizes(g,F):
                    W &= fix[g]
                    if not W:
                        return False
        return True

    # Enumerate up to full graph conjugacy, pruning only hereditary failures.
    trivial = frozenset({0})
    seen, stack = {trivial}, [(trivial,(),root)]
    by_order, by_class = Counter({1:1}), Counter({1:1})
    valid_reps = [trivial]
    noncyclic = Counter()
    while stack:
        H,gens,W = stack.pop()
        for g in sorted(allowed-H):
            if not (W & fix[g]):
                continue
            newgens = gens+(g,)
            J = close(newgens)
            if J in seen or not J <= allowed:
                continue
            cols = [conjs(a) for a in J]
            orbit = {frozenset(x) for x in zip(*cols)}
            seen.update(orbit)
            if not valid(J):
                continue
            by_order[len(J)] += len(orbit)
            by_class[len(J)] += 1
            if all(len(close([a])) != len(J) for a in J):
                noncyclic[len(J)] += len(orbit)
            valid_reps.append(J)
            stack.append((J,newgens,W & fix[g]))

    # Verify the full numerator on every element class that occurs in any
    # valid group, without assuming the face hypothesis implies polynomiality.
    s = (n-1)*(len(S)-2)
    polynomials = {}
    max_height = 0
    for g,C in elt_classes:
        if g not in allowed:
            continue
        p = aut[g]
        vc,ec = list(cycles(p)),list(cycles(ep[g]))
        q = lcm(*(len(c) for c in vc))
        eps = 1 if p[0] < n else -1
        d = len(ec)-len(vc)+int(eps == 1)
        cols = [tuple(sum(v[0] in edges[i] for i in e) for v in vc) for e in ec]
        cols.sort(key=lambda col:next(i for i,c in enumerate(col) if c))
        ends = [max(j for j,col in enumerate(cols) if col[i]) for i in range(len(vc))]
        terms = [[(i,c) for i,c in enumerate(col) if c] for col in cols]
        last = [[(i,c) for i,c in pairs if ends[i] == j] for j,pairs in enumerate(terms)]

        def count(m):
            @cache
            def rec(j,rem):
                if j == len(cols):
                    return int(not any(rem))
                pairs = terms[j]
                hi = min(rem[i]//c for i,c in pairs)
                if last[j]:
                    i,c = last[j][0]
                    k = rem[i]//c
                    if k > hi or any(rem[i] != k*c for i,c in last[j]):
                        return 0
                    rg = (k,)
                else:
                    rg = range(hi+1)
                total = 0
                for k in rg:
                    left = list(rem)
                    for i,c in pairs:
                        left[i] -= k*c
                    total += rec(j+1,tuple(left))
                return total
            result = rec(0,(m,)*len(vc))
            rec.cache_clear()
            return result

        # Period divides q and fixed dimension is d. Thus the series times
        # (1-t^q)^(d+1) has degree strictly below B, also for nonintegral slices.
        B = q*(d+1)
        L = [count(m) for m in range(B)]
        max_height = max(max_height,B-1)
        E = sum(sum((-1)**j*comb(d+1,j)*L[m-q*j] for j in range(m//q+1))*t**m
                for m in range(B))
        D = sp.cancel((1-t)*(1-eps*t)*sp.prod(1-t**len(c) for c in ec)/
                      sp.prod(1-t**len(c) for c in vc))
        f = sp.Poly(sp.cancel(E*D/(1-t**q)**(d+1)),t,domain=sp.ZZ)
        coeff = tuple(int(f.nth(j)) for j in range(s+1))
        assert f.degree() == s and coeff == coeff[::-1] and coeff[0] == 1
        for h in C:
            polynomials[h] = coeff

    # Independent effectivity check: convolution by a virtual real character
    # acts on each irrep by |H| times its multiplicity divided by its dimension.
    # The class-sum matrix sees each irrep, so it suffices to check its roots.
    least = {}
    for H in valid_reps:
        todo,cl = set(H),[]
        inv = {g:ix[inverse[g]] for g in H}
        while todo:
            g = min(todo)
            C = {mul(mul(a,g),inv[a]) for a in H}
            todo -= C
            cl.append(sorted(C))
        for i in range(2,s//2+1):
            Z = sp.Matrix([[sum(polynomials[mul(c[0],inv[b])][i] for b in e) for e in cl]
                           for c in cl])
            roots = Z.charpoly().as_poly().ground_roots()
            assert sum(roots.values()) == len(cl)
            least[i] = min(least.get(i,min(roots)),min(roots))
            assert min(roots) >= 0
    print("GRAPH",n,S,"faces dim>1",len(faces),"eligible element classes",
          sum(g in allowed for g,C in elt_classes),"max interpolation height",max_height,
          "face-valid subgroups by order",dict(sorted(by_order.items())),
          "conjugacy classes by order",dict(sorted(by_class.items())),
          "noncyclic valid subgroups by order",dict(sorted(noncyclic.items())),
          "identity numerator",polynomials[0],"min central eigenvalue by degree",least,
          flush=True)

for n,S in [(4,(0,1,2,3)),(5,(0,1,2)),(6,(0,1,2)),(6,(0,1,3)),
            (7,(0,1,2)),(7,(0,1,3))]:
    census(n,S)
print("DONE")
```
