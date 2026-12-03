```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

def audit_classification():
    # Let H be induced by the degree-8 vertices. If H contains an odd
    # cycle, take a shortest one in H. Its vertices all have degree 8.
    # A vertex of H sees at most two cycle vertices; outside H it sees
    # at most floor(length/2). A 5-cycle attaining 40 incidences forces
    # every vertex into one of the five ordinary blow-up classes.
    feasible = [(t, l) for t in range(5) for l in range(5, 21-t, 2)
                if 8*l <= 2*(20-t) + t*(l//2)]
    print("Feasible (number outside H, shortest odd cycle in H):", feasible)

    # Otherwise H is bipartite. Alpha <= 8 and |H| >= 16 force two
    # eight-sets, and all four outsiders have degree exactly seven.
    # Each a in a side misses precisely d_X(a) vertices across the cut.
    pairs = list(combinations(range(4), 2))
    seqs = list(combinations_with_replacement(range(5), 8))
    for em in range(64):
        E = [e for k,e in enumerate(pairs) if em >> k & 1]
        if any(all(e in E for e in combinations(t,2)) for t in combinations(range(4),3)):
            continue
        def image(p):
            return sum(1 << pairs.index(tuple(sorted((p[i],p[j])))) for i,j in E)
        if em != min(map(image, permutations(range(4)))):
            continue
        ind = [s for s in range(1,16) if all((s >> i & s >> j & 1)==0 for i,j in E)]
        lim = [max(s.bit_count() for s in ind if s >> i & 1) for i in range(4)]
        dx = [sum(i in e for e in E) for i in range(4)]
        # If x sees p vertices in A and q in B, both p,q are positive
        # (alpha <= 8). Each a adjacent to x misses all q opposite
        # neighbors, yet N_X(a) is an independent set containing x.
        options = [[(p,7-d-p) for p in range(1,k+1) if 1 <= 7-d-p <= k]
                   for k,d in zip(lim,dx)]
        profiles = survivors = 0
        for profile in product(*options):
            p,q = zip(*profile)
            if sum(p) != sum(q):  # either sum counts the missing cross pairs
                continue
            profiles += 1
            # If q[x]=4 then all p[x] A-neighbors of x see all four
            # outsiders; symmetrically for B. Every nonzero A-mask
            # therefore misses all these universal B vertices.
            ua = max((i for i,j in profile if j==4), default=0)
            ub = max((j for i,j in profile if i==4), default=0)
            def possible(total, universal, opposite):
                return any(sum(s)==total and s.count(4)>=universal
                           and all(z==0 or z>=opposite for z in s) for s in seqs)
            survivors += possible(sum(p),ua,ub) and possible(sum(q),ub,ua)
        print("Bipartite H: X-edge mask", em, "balanced profiles", profiles,
              "after universal-neighbor check", survivors)
        assert not survivors

def endpoint_certificate():
    # Rebuild the endpoint obstruction directly from the paper's rank
    # sequences, separately from both the interval DP and the SAT solver.
    def words(counts, w=()):
        if not any(counts):
            yield w
        for i,k in enumerate(counts):
            if k:
                yield from words(counts[:i]+(k-1,)+counts[i+1:], w+(i,))
    def ends(w):
        return tuple(w[i] for i in sorted({w.index(c) for c in set(w)} |
                          {len(w)-1-w[::-1].index(c) for c in set(w)}))
    def sig(w):
        return (tuple(dict.fromkeys(w)), tuple(dict.fromkeys(w[::-1])))
    W = np.array(list(words((4,4,4))), dtype=np.int8)
    S = np.array(list(combinations(range(12),9)), dtype=np.intp)
    r = np.array((0,8,1,7,2,6,3,5,4))
    P = set()
    good = 0
    for i in range(0,len(W),128):
        V = W[i:i+128, S]
        hits = np.zeros(V.shape[:2], dtype=bool)
        for path in (r,8-r):
            hits |= (abs(V[:,:,path[1:]] - V[:,:,path[:-1]]) != 2).all(axis=2)
        for v in W[i:i+128][~hits.any(axis=1)].tolist():
            P.add(ends(tuple(v)))
            good += 1
    ep = list(words((2,2,2)))
    print("Local avoiding orders:", good, "endpoint mask (bit i = ith lexicographic word):",
          hex(sum(1<<i for i,w in enumerate(ep) if w in P)))
    print("Allowed endpoint words:", " ".join("".join(map(str,w)) for w in sorted(P)))
    permitted = {sig(w) for w in P}
    def restrict(w,i):
        return tuple((x-i)%5 for x in w if (x-i)%5<3)
    hist = Counter()
    for a,b in product(permutations(range(5)),repeat=2):
        hist[sum((restrict(a,i),restrict(b,i)) in permitted for i in range(5))] += 1
    print("Coarser certificate: local (first-order, reverse-last-order) signatures:",
          len(permitted), "of 36; global signature pairs by number passing:", sorted(hist.items()))
    full = Counter(sum(restrict(w,i) in P for i in range(5)) for w in words((2,)*5))
    print("Full endpoint certificate:", sorted(full.items()))
    assert good==476 and sum(full.values())==113400 and not full[5]

audit_classification()
endpoint_certificate()
```
