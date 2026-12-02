```python
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from sympy import nextprime
from time import monotonic

patterns = {
    5: ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1)),
    6: ((0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (0, 3)),
    7: ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1)),
}

def representatives(E):
    k = len(E)
    L = {(p-r, q-s) for p,q in E for r,s in E}
    # Coordinates of rooted omissions are in L=D-D. Equality of two
    # coordinates uses 2L. Testing y-x=d'-d uses 3L. Since 0 is in L
    # and L=-L, the following sign-reduced signature determines both.
    F = sorted({(p+r+t, q+s+u) for p,q in L for r,s in L for t,u in L
                if (p+r+t, q+s+u) > (0, 0)})
    def sig(n, a):
        return tuple(j for j,(p,q) in enumerate(F) if (p+q*a) % n == 0)
    N = max(k, max(abs(p*s-q*r) for p,q in F for r,s in F),
            max(max(abs(p), abs(q)) for p,q in F))
    reps = {}
    def add(n, a):
        D = tuple(sorted({(p+q*a) % n for p,q in E}))
        if len(D) == k:
            reps.setdefault(sig(n, a), (n, a, D))
    # Two independent zero forms force n to divide their determinant.
    # A nonzero horizontal zero form also forces n <= N.
    for n in range(k+1, N+1):
        for a in range(n):
            add(n, a)

    P = int(nextprime(max(N, len(F)+1)))
    add(P, next(a for a in range(P) if not sig(P, a)))
    # In rank one, the zero forms on a primitive line Z*(p,q) are
    # exactly the multiples of ell*(p,q), where ell divides some
    # coefficient multiplier appearing in F. Realize that exact order
    # in Z/(P*ell), with no other line vanishing even modulo P.
    choices = set()
    for r,s in F:
        if s:
            j = gcd(abs(r), abs(s))
            for ell in range(1, j+1):
                if j % ell == 0:
                    choices.add((r//j, s//j, ell))
    for p,q,ell in sorted(choices):
        b = (-p * pow(q, -1, P)) % P
        c = next(c for c in range(ell) if gcd(p+q*c, ell) == 1)
        a = b if ell == 1 else b + P*(((c-b)*pow(P, -1, ell)) % ell)
        n = P*ell
        expected = tuple(i for i,(r,s) in enumerate(F)
                         if r*q == s*p and gcd(abs(r), abs(s)) % ell == 0)
        assert sig(n, a) == expected
        add(n, a)
    def rank(h):
        if not h:
            return 0
        p,q = F[h[0]]
        return 2 if any(p*F[i][1] != q*F[i][0] for i in h) else 1
    print("classification k, |F|, determinant/coordinate cutoff, auxiliary prime,"
          " valid signatures by rank:", k, len(F), N, P,
          dict(sorted(Counter(map(rank, reps)).items())), flush=True)
    return reps

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(it):
    return sum(1 << x for x in it)

def powerset(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x

def solve(n, a, D):
    target = (1 << len(D)) + 1
    L = {(x-y) % n for x in D for y in D}
    U = sorted({(x-d) % n for x in L for d in D})
    blocks = {}
    for u in U:
        C = mask((d+u) % n for d in D)
        blocks.setdefault(C, u)
    V = sorted({x for C in blocks if C & 1 for x in powerset(C)})
    point_hosts = {z: 0 for z in L}
    for i,C in enumerate(blocks):
        for z in bits(C):
            if z in L:
                point_hosts[z] |= 1 << i
    H = {}
    for x in V:
        h = (1 << len(blocks))-1
        for z in bits(x):
            h &= point_hosts[z]
        assert h
        if h & (h-1):
            H[x] = h

    # Every clique exceeding 2^k has no uniquely hosted omission.
    # Translate a largest omission so it contains zero, then choose its
    # least rooted mask. Every other omission must be in V.
    def rooted_min(x):
        pts = tuple(bits(x))
        return min(mask((z-y) % n for z in pts) for y in pts)
    anchors = [x for x in H if x & 1 and x == rooted_min(x)]
    nodes = hard = largest = 0
    for M in anchors:
        pool = [x for x,h in H.items() if h & H[M] and x.bit_count() <= M.bit_count()]
        largest = max(largest, len(pool))
        if len(pool) < target:
            continue
        hard += 1
        pool.remove(M)
        pool.sort(key=lambda x: (-H[x].bit_count(), x))
        A = [mask(j for j,y in enumerate(pool) if x != y and H[x] & H[y])
             for x in pool]

        def search(P, need):
            nonlocal nodes
            nodes += 1
            if not need:
                return ()
            if P.bit_count() < need:
                return None
            left, color, order = P, 0, []
            while left:
                color += 1
                q = left
                while q:
                    b = q & -q
                    i = b.bit_length()-1
                    order.append((i, color))
                    left ^= b
                    q = (q ^ b) & ~A[i]
                if color + left.bit_count() < need:
                    return None
            for i,c in reversed(order):
                if c < need:
                    return None
                ans = search(P & A[i], need-1)
                if ans is not None:
                    return (pool[i],) + ans
                P ^= 1 << i
            return None

        ans = search((1 << len(pool))-1, target-1)
        if ans is not None:
            W = sorted((M,) + ans)
            assert len(set(W)) == target
            shifts = [next(u for C,u in blocks.items() if not ((x|y) & ~C))
                      for x,y in combinations_with_replacement(W, 2)]
            print("COUNTEREXAMPLE n, parameter, D:", n, a, D)
            print("distinct omission masks:", W)
            print("shifts for lexicographic index pairs i<=j:", shifts, flush=True)
            raise SystemExit
    return largest, hard, nodes

started = monotonic()
for k,E in patterns.items():
    reps = representatives(E)
    solved = hard_graphs = hard_anchors = total_nodes = 0
    maxpool = (0,0,0)
    maxnodes = (0,0,0)
    for n,a,D in reps.values():
        largest, hard, nodes = solve(n, a, D)
        solved += 1
        hard_graphs += bool(hard)
        hard_anchors += hard
        total_nodes += nodes
        maxpool = max(maxpool, (largest,n,a))
        maxnodes = max(maxnodes, (nodes,n,a))
    print("ALL SIGNATURES SOLVED: k, optimum, signatures, signatures needing branching,"
          " hard anchors, search nodes:", k, 1 << k, solved, hard_graphs,
          hard_anchors, total_nodes)
    print("largest anchor pool (size,n,a), largest search (nodes,n,a):",
          maxpool, maxnodes, "elapsed seconds:", round(monotonic()-started, 2), flush=True)
```
