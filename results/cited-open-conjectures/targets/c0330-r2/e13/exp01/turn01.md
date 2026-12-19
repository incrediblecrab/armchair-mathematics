```python
from collections import Counter
from itertools import combinations
from math import comb
import networkx as nx

def starts_path(g, v, order):
    def extend(x, used):
        return len(used) == order or any(
            extend(y, used | {y}) for y in g[x] if y not in used
        )
    return extend(v, {v})

M, k = 13, 5
base = nx.Graph([(0,1),(0,2),(0,3),(1,4),(1,5),
                 (6,7),(6,8),(6,9),(7,10),(7,11),(7,12)])
missing = list(nx.non_edges(base))
assert not any(starts_path(base, v, k) for v in base)
for a, b in missing:
    base.add_edge(a, b)
    assert any(starts_path(base, v, k) for v in base)
    base.remove_edge(a, b)
benchmark = (5*M - 4 + 5)//6  # Theorem 2.1(iii)
assert base.number_of_edges() == benchmark
threshold = comb(M, 2) - benchmark + 1
Ds = [D for D in range(M-1) if comb(k-1,2)+1+(M-k)*D >= threshold]
print("P5 benchmark, successful additions, improvement threshold, possible D:",
      benchmark, len(missing), threshold, Ds)

for D in (8, 9):
    p = M-1-D
    need = threshold-comb(D+1, 2)
    rows = set()
    for w in range(1, D+1):
        for h in range(p+1):
            for S in range(h*(p+1), h*min(D,p-1+w)+1):
                for q in range(comb(w,2), comb(D,2)+1):
                    if w == 1 and q:
                        continue
                    Tmax = min(2*q, p*D-S)
                    bmax = S+(p-h)*p
                    for b in range(max(0,need+q-Tmax), bmax+1):
                        for T in range(max(0,need+q-b), Tmax+1):
                            rows.add((h,S,q,b,T))
    print("D =", D, "necessary (h,S,q,b,T):", sorted(rows))
    print("  unique-cover survivors:", sorted(r for r in rows if r[3]+r[4] <= p*D))
    overlaps = set()
    for h,S,q,b,T in rows:
        assert b == S+(p-h)*p
        # Equality makes each cover independent and each nonmandatory
        # cover member degree p. Its neighbors lie in the reverse difference.
        for overlap in range(h,p):
            if p-overlap >= p:
                overlaps.add((h,overlap))
    print("  possible (h,intersection size) for distinct covers:", sorted(overlaps))

# D=8, disjoint covers force K4,4. No isolate can belong to a
# four-cover, hence no isolate in B can cross; |B|=8 and s=4.
D, s, r = 8, 4, M-k
Y = s+k
slack = comb(k-1,2)+1+r*D-threshold
profiles = [(i,z) for i in range(slack+1) for z in range(slack-i+1)]
good = min(r-2*i-z for i,z in profiles)
cross_cap = max(r*(Y-D)+2*i+z for i,z in profiles)
cross_need = D*(s-(Y-D))
print("D=8 omission profiles, guaranteed good vertices, cross cap, cross need:",
      len(profiles), good, cross_cap, cross_need)
assert good > 0 and cross_need > cross_cap

D, p = 10, 2
star_cap = max(b+min(2*q,p*D-b)-q
               for b in range(3,D+1) for w in range(1,D+1) if b <= p-1+w
               for q in range(comb(w,2),comb(D,2)+1))
print("D=10 X caps for b<=2 and for star with b>=3:", 2+p*D//2, star_cap)

# At minimum cover size two, an isolated J vertex would be tight but
# unable to start a P4. Enumerate *all* nonsingleton component multisets
# on ten vertices through eight edges. Beyond the atlas, only an
# eight-vertex tree fits: its other two vertices need at least one edge.
components = [g for g in nx.graph_atlas_g()
              if 2 <= len(g) <= 7 and g.number_of_edges() <= 8 and nx.is_connected(g)]
components.extend(nx.nonisomorphic_trees(8))
types = [(len(g), g.number_of_edges(), max(map(len,nx.find_cliques(g))),
          sum(not starts_path(g,v,4) for v in g)) for g in components]
counts = Counter()
caps = {}
witnesses = Counter()

def visit(start, n, q, w, u):
    if n == D:
        counts[q] += 1
        for case, qmax, cover_cap, joint_cap in (
            ("unique",7,2*(w+1),20), ("intersecting",8,w+2,21)
        ):
            if q <= qmax:
                # X <= b+q-u and X <= (b+T)-q.
                cap = min(cover_cap+q-u, joint_cap-q)
                key = (case,q)
                caps[key] = max(caps.get(key, -100), cap)
                witnesses[case] += int(cap >= threshold-comb(D+1,2))
        return
    for i in range(start,len(types)):
        v,e,cl,bad = types[i]
        if n+v <= D and q+e <= 8:
            visit(i,n+v,q+e,max(w,cl),u+bad)

visit(0,0,0,0,0)
print("D=10 (q, #unlabeled J, max unique X bound, max intersecting X bound):")
for q in sorted(counts):
    print(" ", (q,counts[q],caps.get(("unique",q)),caps.get(("intersecting",q))))
print("D=10 J reaching X>=13:", dict(witnesses))

# D=11, p=1: if H is empty, the T crossing rows are connected in J
# through pairs of different colors at distance <=2 (intermediate rows
# may be noncrossing), so q>=T-1. A one-edge H cannot support B.
# In a spanning star the common K_s for a center-leaf nonedge uses
# noncrossing rows, giving q >= C(s,2)+ceil(T/2), T <= D-s.
D = 11
print("D=11 required X, empty-H cap, spanning-star cap:",
      threshold-comb(D+1,2), 1,
      max(s+(D-s)//2-comb(s,2) for s in range(4,D+1)))
```
