```python
from collections import Counter
from functools import cache
from itertools import combinations, product

def mask(xs):
    return sum(1 << x for x in xs)

def counts(n, edges):
    a = [0]*n
    for i,j in edges:
        a[i] |= 1 << j
        a[j] |= 1 << i
    @cache
    def p(s):
        if not s:
            return 1
        b = s & -s
        t = s ^ b
        ns = a[b.bit_length()-1] & t
        total = 0
        while ns:
            j = ns & -ns
            total += p(t ^ j)
            ns ^= j
        return total
    return p

def edge(i,j):
    return min(i,j), max(i,j)

# Strengthen the previous 13-cut test. If X=F+C with F odd, C even,
# H complete across F,C, and X has a 6-matching, its extension leaves
# a 5-matching on Y=V-X. EVERY exposable z in Y must H-see every c in C:
# otherwise Y+c matches whereas X-c does not. Switching the exposed z
# along its G-neighbors in Y exposes at least 1+d_G[Y](z) vertices.
print("13-cut: |F|, |C|, minimum exposable vertices in Y, forced degree at each c")
for f in (5,7,9):
    c = 13-f
    exposed = 1 + (10-(9-c))
    print(f,c,exposed,f+exposed)
    assert f+exposed > 9

# A B-blind outsider has at most two H-neighbors among the ordinary K4.
# Two blind outsiders together with that K4 always match even if there
# is NO edge between the outsiders. B is near-perfect by the root.
# Thus the 13-cut prohibits two blind outsiders.
slacks = [s for s in range(16) if s.bit_count() <= 2]
hist = Counter()
for m,n in product(slacks,repeat=2):
    es = set(combinations(range(4),2))
    es |= {(i,j) for j,z in ((4,m),(5,n)) for i in range(4) if not z>>i&1}
    hist[counts(6,es)(63)] += 1
print("two B-blind outsiders: PM count on K4+two outsiders -> labeled mask pairs",
      sorted(hist.items()))
assert min(hist)>0

# D=B by the rooted census at c<=2. First suppose S contains B.
# Three extra vertices outside B,u,v remain. The only possible B-blind
# extras are ordinary rows (G-adjacent to both endpoints) and at most
# one blind outsider z. At least one extra must G-see B for S to match.
# Ignore the exceptional pair in which BOTH endpoints H-see z.
hist = Counter()
for accessible in range(1,8):
    blind = 7 ^ accessible
    for hu,hv in product(range(8),repeat=2):
        if max(hu.bit_count(),hv.bit_count())>2:
            continue
        if ((hu|hv)&blind).bit_count()>1 or hu&hv&blind:
            continue
        if any(not (hu>>i&1) and not (hv>>j&1) and accessible>>k&1
               for i,j,k in ((i,j,3-i-j) for i in range(3)
                              for j in range(3) if i!=j)):
            continue
        hist[accessible.bit_count(),hu.bit_count(),hv.bit_count(),hu==hv]+=1
        assert hu==hv and hu.bit_count()==2
print("B-containing witness: (#accessible, missing degrees, equal) -> patterns",
      sorted(hist.items()))

# For S omitting b in D, test both single alternating-path flips and
# the double flip. After flipping both paths, an edge between the two
# leftover endpoints must be missing for each legal reassignment.
hist = Counter()
for hu,hv in product(slacks,repeat=2):
    def usable(i,j):
        return not hu>>i&1 and not hv>>j&1
    if any(usable(i,j) for i,j in ((0,1),(1,0),(2,3),(3,2))):
        continue
    missing = {tuple(sorted(set(range(4))-{i,j})) for i,j in product(range(4),repeat=2)
               if i!=j and usable(i,j)}
    U = {i for i in range(4) if hu>>i&1}
    W = {i for i in range(4) if hv>>i&1}
    assert len(U)==len(W)==2
    if U==W:
        assert missing == {tuple(sorted(U))}
        hist["equal, pair joined in H"]+=1
    else:
        assert U.isdisjoint(W) and missing=={edge(i,j) for i,j in product(U,W)}
        hist["disjoint, full H cross"]+=1
print("B-omitting witness: path-endpoint slack patterns", sorted(hist.items()))

# If a blind outsider z H-sees any ordinary row u, it sees at most two;
# choose an ordinary v that it does NOT H-see. Equal slack pairs are
# impossible on uv. Disjoint pairs cost z seven B edges, zu, and both
# vertices of L(v), distinct from u since the ordinary rows form K4.
print("blind outsider in a row slack: disjoint-pattern degree lower bound",7+1+2)
assert 7+1+2>9

# Thus all slacks are B-accessible, and turn 8 exhausts the multiplicity
# partitions. Close its last three (3,1) templates. In each, a required
# witness matching forces a PM on an eight-set C; it need not be a PM
# of the graph of individually fixed G-edges.
V = range(24)
B = set(range(5,12))
P = (12,13)
E = set(combinations(V,2))
for Q,omitted in [((14,15),5),((14,15),11),((4,14),5)]:
    columns = B-{omitted}
    C = columns | set(P)
    F = {0,1,2,*Q}
    X = C|F
    S = {0,3,*Q,*C}
    H = {(i,j) for i in range(5) for j in B if (i,j)!=(4,5)}
    H |= {edge(i,j) for i,j in product(range(3),P)}
    H |= {edge(3,j) for j in Q}
    H |= {edge(i,j) for i,j in product(P,Q)}
    H |= {edge(i,j) for i,j in product(columns,Q)}
    assert all(edge(i,j) in H for i,j in product(F,C))
    assert all(edge(i,j) in H for i,j in product(Q,C))
    assert len(X)==13 and len(S)==12
    sat = {i for i in V if sum(i in e for e in H)==9}
    fixed = {e for e in E-H if set(e)&sat}
    pf = counts(24,fixed)
    p = counts(24,E-H)
    near = [pf(mask(F-{i})) for i in sorted(F)]
    assert max(near)>0
    s = mask(S)
    reduced = s ^ mask((0,3))
    assert p(s)==p(reduced)==p(mask(Q))*p(mask(C))>0
    # In any completion preserving this witness, Q and C still have
    # no crossing G-edges. Thus p(C)>0 is compulsory in the completion.
    print("3+1: Q, omitted, S, X, p(S), p(reduced), p(comp), p(C), fixed near-counts on F:",
          Q,omitted,hex(s),hex(mask(X)),p(s),p(reduced),p(((1<<24)-1)^s),p(mask(C)),near)
print("All three remaining (3,1) templates violate the 13-cut if their witness survives.")
```
