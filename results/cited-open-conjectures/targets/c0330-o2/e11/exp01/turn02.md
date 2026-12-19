```python
from fractions import Fraction
from itertools import combinations, product
import networkx as nx

r, Q, D, threshold = 10, 7, 11, 94

def slack(j):
    return D*(r-j) + j*j + 2*Q - threshold

def max_without_high_high(j):
    # Guess the high rows and columns up to relabeling. Low vertices have
    # capacity seven; forbid high-high cells. Integral flows are 0-1 blocks.
    best = 0
    for h,l in product(range(j+1), repeat=2):
        N = nx.DiGraph()
        source, sink = 2*j, 2*j+1
        for i in range(j):
            N.add_edge(source, i, capacity=j if i<h else 7)
            N.add_edge(j+i, sink, capacity=j if i<l else 7)
            for t in range(j):
                if i>=h or t>=l:
                    N.add_edge(i, j+t, capacity=1)
        best = max(best, nx.maximum_flow_value(N, source, sink))
    return best

def profiles(j, cross_degree):
    # Repair a cross edge with both cross-degrees at least cross_degree.
    # Its endpoints survive. No upper bound on |C| is needed.
    for u,a,b in product(range(r-j+1), range(j), range(j)):
        c = r-u-a-b
        if c < 0:
            continue
        if max(cross_degree-b-1, cross_degree-a-1) > 3:
            continue
        if {r-u-a, r-u-b} & {5,6}:
            continue
        yield u,a,b,c

def full_intersection_active(j, profile):
    _,a,b,_ = profile
    x,y = j-a,j-b
    # Every unmarked survivor sees the opposite marked endpoint.
    # A marked endpoint sees every unmarked survivor on the opposite side.
    return (x-1)+(y-1)+int(x>=2)+int(y>=2)

for j in (9,10):
    required = j*j-slack(j)
    maximum = max_without_high_high(j)
    left = list(profiles(j,8))
    print("j, required cross edges, exact maximum without high-high, repair profiles:",
          j, required, maximum, left)
    assert maximum < required and not left

for j in (8,7):
    assert slack(j) < j  # Guarantees both a full row and a full column.
    counts = [(t,full_intersection_active(j,t)) for t in profiles(j,j)]
    print("j, hole budget, (profile, mandatory active block vertices):",
          j, slack(j), counts)
    left = [t for t,active in counts if active <= 5]
    if j == 8:
        assert not left
    else:
        left7 = left
assert set(left7) == {(0,3,6,1),(0,6,3,1)}

# Independent check of the proposed nine-hole lower bound at j=8.
cells = set(product(range(4),repeat=2))
min_holes = min(
    len({(i,t) for i,t in cells if i in iso or t+4 in iso} - {(0,0)})
    for iso in combinations(range(8),3)
)
print("j=8: original holes needed to isolate three, even ignoring fullness:", min_holes)
assert min_holes > slack(8)

# At j=7 the first surviving profiles retain all three I and force four
# active block vertices. An isolated i has all its neighbors in the ten
# omissions, so costs at least one degree deficit.
patterns = []
for t in left7:
    u,a,b,c = t
    needed = 3-u - (5-full_intersection_active(7,t))
    for ds in product(range(slack(7)+1), repeat=3):
        for holes in range(slack(7)+1):
            if sum(ds)+holes <= slack(7) and sum(d>0 for d in ds) >= needed:
                patterns.append((t,ds,holes))
assert all(sorted(ds)==[0,1,1] and holes==0 for _,ds,holes in patterns)
print("j=7: forced (sorted I deficits, cross holes):",
      sorted({(tuple(sorted(ds)),holes) for _,ds,holes in patterns}))

# Both degree-ten vertices are isolated in the first repair and therefore
# see EVERY first omission. Repair a cross edge between two first omissions.
# Both former isolates now see retained endpoints. The degree-eleven vertex
# cannot be isolated by ten omissions and is not an endpoint.
second_bounds = []
for t,ds,holes in patterns:
    _,a,b,_ = t
    assert a*b > 0 and holes == 0
    for t2 in left7:
        assert t2[0] == 0
        active_I = sum(d==1 for d in ds) + sum(11-d>r for d in ds)
        second_bounds.append(active_I + full_intersection_active(7,t2))
print("j=7: minimum active vertices in the second repair:", min(second_bounds))
assert min(second_bounds) > 5

# All distances now <=4. At a distance-four pair, I has six vertices.
# If an i had no internal O-neighbor, repairing any incident edge could
# remove at most four outside neighbors plus the repaired edge.
assert all(d-4-1 > 3 for d in range(11-slack(4),12))
# Hence every i has an internal repair, giving outside degree <=4+3.
# With deficit z and I-degree q it misses at most z+q of the four A vertices.
# A deficit-zero, I-degree-zero witness has all four A and seven outsiders.
witness_profiles = []
for outside, omitted_A in product(range(5),range(4)):
    omitted_I = r-outside-omitted_A
    if 0 <= omitted_I <= 5 and 7-outside + 4-omitted_A-1 <= 3:
        witness_profiles.append((outside,omitted_A,omitted_I))
print("j=4: (outside, A, I) omissions for the witness repair:", witness_profiles)
assert witness_profiles == [(4,3,3)]

I = tuple(range(6))
Iedges = tuple(combinations(I,2))
configs = 0
min_witnesses, min_cross, min_internal = 6, 9, 9
for e in range(slack(4)+1):
    for edges in combinations(Iedges,e):
        q = [sum(i in edge for edge in edges) for i in I]
        for ds in product(range(slack(4)-e+1),repeat=6):
            if sum(ds)+e > slack(4):
                continue
            configs += 1
            witnesses = [i for i in I if ds[i]==q[i]==0]
            min_witnesses = min(min_witnesses,len(witnesses))
            assert witnesses
            for i in witnesses:
                for X in combinations([v for v in I if v!=i],3):
                    # X and three A form O intersection T.
                    cross = sum(max(0,3-ds[v]-q[v]) for v in X)
                    inside_X = sum(v in X and w in X for v,w in edges)
                    min_cross = min(min_cross,cross)
                    min_internal = min(min_internal,cross+inside_X)
print("j=4: labeled deficit/I-edge configurations, minimum witnesses:",
      configs,min_witnesses)
print("j=4: minimum certified cross edges, internal edges incl. F[X], allowed:",
      min_cross,min_internal,slack(4))
assert min_cross > slack(4)

# At h<=3, charge each anchor vertex its outside degree plus half its
# internal degree. An internal repair loses no outside edge; otherwise
# an incident repair can lose one. The core outside the anchor costs <=Q.
h = 3
charges = [(Fraction(2*out+inside,2),out,inside)
           for out,inside in product(range(D+1),repeat=2)
           if out+inside <= D and out <= h+3+int(inside==0)]
best = max(charges)
bound = Q+r*best[0]
print("h=3: maximum (charge, outside degree, inside degree):", best)
print("conditional E upper bound versus improvement threshold:", bound, threshold)
assert bound == 92 < threshold
```
