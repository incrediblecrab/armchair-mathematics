```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import networkx as nx

# Independent coverage audit: start with *unrooted* nonisomorphic trees,
# distinguish each possible root, and compute the rooted automorphism order.
def rooted(G, v, parent):
    children = [rooted(G, w, v) for w in G[v] if w != parent]
    codes = sorted(c[0] for c in children)
    aut = 1
    for _, a, _, _ in children:
        aut *= a
    for m in Counter(codes).values():
        aut *= factorial(m)
    return "(" + "".join(codes) + ")", aut, 1 + sum(c[3] for c in children), sum(c[2] for c in children)

catalog = []
for n in range(1, 11):
    rooted_types = {}
    graphs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for G in graphs:
        for v in G:
            code, aut, even, odd = rooted(G, v, None)
            old = rooted_types.setdefault(code, (aut, even, odd))
            assert old == (aut, even, odd)
    for code, (aut, even, odd) in sorted(rooted_types.items()):
        for c in (0, 1):
            p, q = (odd, even) if c else (even, odd)
            for marked in (0, 1):
                catalog.append((n, p, q, int(not marked), int(marked and not c),
                                int(marked and c), aut))

def count_shapes(p, q, f, a, b):
    cnt = weight = 0
    def visit(start, p0, q0, f0, a0, b0, den):
        nonlocal cnt, weight
        if not (f0 or a0 or b0):
            if p0 == q0 == 0:
                cnt += 1
                w, rem = divmod(factorial(p)*factorial(q), den)
                assert rem == 0
                weight += w
            return
        for i in range(start, len(catalog)):
            n, cp, cq, cf, ca, cb, aut = catalog[i]
            if n > p0 + q0 - (f0 + a0 + b0 - 1):
                break
            bounds = [x//y for x,y in zip((p0,q0,f0,a0,b0),(cp,cq,cf,ca,cb)) if y]
            d = den
            for m in range(1, min(bounds)+1):
                d *= aut*m
                visit(i+1, p0-m*cp, q0-m*cq, f0-m*cf, a0-m*ca, b0-m*cb, d)
    visit(0,p,q,f,a,b,1)
    return cnt, weight

# Rooted-forest determinant of K_{p,q}:
# (q+z)^p (p+w)^q - pq (q+z)^(p-1) (p+w)^(q-1).
# Substitute z=x+y, w=x+t; take [x^f y^a t^b]. This counts
# labeled forests with unported roots and attachments by polarity.
def term(n, d, k):
    return comb(n,k)*d**(n-k) if 0 <= k <= n else 0
def determinant_count(p,q,f,a,b):
    ans = 0
    for fp in range(f+1):
        i, j = fp+a, f-fp+b
        coeff = term(p,q,i)*term(q,p,j) - p*q*term(p-1,q,i)*term(q-1,p,j)
        ans += coeff*comb(i,a)*comb(j,b)
    return ans

audit = defaultdict(Counter)
for p,q in ((3,7),(4,6),(5,5)):
    for f in range(8-q):
        for a in range(8-q-f):
            for b in range(8-p-f):
                if p == q and a > b:
                    continue
                count, weight = count_shapes(p,q,f,a,b)
                assert weight == determinant_count(p,q,f,a,b), (p,q,f,a,b)
                h = audit[p,q,f]
                h["shapes"] += count
                h["private labeled"] += weight
                h["terminal labeled too"] += weight*3**(a+b)
expected = [222,1240,1466,1291,2301,845]
assert [v["shapes"] for k,v in sorted(audit.items())] == expected
for k,v in sorted(audit.items()):
    print("orbit and determinant audit", k, dict(v))
print("totals", dict(sum(audit.values(), Counter())))

# Independently audit the closest printed fixed-degree sample, not a
# proposed counterexample. Use Warshall transitive closure, not the
# search's cut encoding, and check every allowed deletion per removed arc.
out = [(1,2,7),(3,4,9),(0,1,3),(0,2,4),(0,3,10),
       (1,7,8,9),(2,5,8,11),(2,5,6,9),(3,4,6,12),(4,5,7,8),
       (6,),(1,),(0,)]
piece = [(i,j) for i,ns in enumerate(out) for j in ns]
V = [(i,j) for i in range(10,13) for j in range(10,13) if i!=j]
def embed(i,c): return i+10*c if i<10 else i+30
full = [(embed(i,c),embed(j,c)) for c in range(4) for i,j in piece]
def audit_graph(n,E,real):
    rows = [1<<i for i in range(n)]
    for i,j in E:
        assert not rows[i] & (1<<j)
        rows[i] |= 1<<j
    allv = (1<<n)-1
    deletions = [(s, allv ^ sum(1<<i for i in s))
                 for k in (0,1,2) for s in combinations(range(n),k)]
    def strong(live):
        rr = [x&live for x in rows]
        ks = [k for k in range(n) if live>>k&1]
        for k in ks:
            b, dst = 1<<k, rr[k]
            if dst != b:
                for i in ks:
                    if rr[i]&b:
                        rr[i] |= dst
        return all(rr[i]==live for i in ks)
    assert all(strong(live) for _,live in deletions)
    deg = Counter((sum((x>>i)&1 for x in rows)-1, rows[i].bit_count()-1) for i in range(n))
    disp = []; witness_counts = Counter(); witnesses = {}
    for i,j in real:
        rows[i] ^= 1<<j
        failures = [s for s,live in deletions if live>>i&1 and live>>j&1 and not strong(live)]
        rows[i] ^= 1<<j
        witness_counts[len(failures)] += 1
        if failures: witnesses[i,j] = failures[0]
        else: disp.append((i,j))
    print("n", n, "deletions passed", len(deletions), "(in,out)", sorted(deg.items()),
          "critical", len(witnesses), "dispensable", len(disp),
          "failure-witness multiplicities", sorted(witness_counts.items()), flush=True)
    return sorted(disp)
local_bad = audit_graph(13,piece+V,piece)
print("local dispensable arcs",local_bad,flush=True)
global_bad = audit_graph(43,full,full)
assert global_bad == sorted((embed(i,c),embed(j,c)) for c in range(4) for i,j in local_bad)
print("dispensability transfers exactly for all four copies")
```
