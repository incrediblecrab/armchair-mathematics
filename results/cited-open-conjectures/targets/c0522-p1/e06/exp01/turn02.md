```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import cache

# A minimum-codegree nonedge has codegree <= 2 at n=22.
# If all nonedges have codegree >= 3, equality in the two-walk bound
# forces 7-regularity, no triangles, and codegree exactly 3 on nonedges.
ds = [d for d in range(8) if 3*(21-d) <= 6*d]
assert ds == [7] and 3*14 == 6*7
# Then H^2 = 4I - 3H + 3J for the adjacency matrix H.
# On 1-perp the roots are 1,-4; the adjacency matrix has trace zero.
mult = [(21-g,g) for g in range(22) if 7+(21-g)-4*g == 0]
print("minimum codegree >=3: possible degrees", ds, "possible multiplicities", mult)
assert not mult

def shapes(c):
    out = []
    for t in range(5):
        for i,j in product(range(1,10,2), repeat=2):
            for other in [(),(1,),(2,),(1,1)]:
                if sum(other)>c or sum(n%2 for n in other)!=t:
                    continue
                sizes = (i,j)+other
                if sum(sizes)+t!=10:
                    continue
                # Across components every edge is forced in H except az.
                if any(10-t-n-int(h<2 and v==0)>7
                       for h,n in enumerate(sizes) for v in range(n)):
                    continue
                out.append((t,i,j,other))
    return out

def matching_count(adj):
    @cache
    def p(s):
        if not s:
            return 1
        v = s & -s
        r = s ^ v
        ys = r & adj[v.bit_length()-1]
        total = 0
        while ys:
            w = ys & -ys
            ys ^= w
            total += p(r ^ w)
        return total
    return p((1<<len(adj))-1)

for c in range(3):
    print("codegree", c, "degree-compatible Tutte shapes:", shapes(c))
for t,i,j,other in shapes(2):
    sizes = (i,j)+other
    parts = []
    start = t
    g = [((1<<10)-1) ^ (1<<v) for v in range(10)]
    for s in sizes:
        parts.append(range(start,start+s))
        start += s
    for C,D in combinations(parts,2):
        for v,w in product(C,D):
            g[v] &= ~(1<<w)
            g[w] &= ~(1<<v)
    after = matching_count(g)
    a,z = parts[0][0],parts[1][0]
    g[a] |= 1<<z
    g[z] |= 1<<a
    before = matching_count(g)
    assert before>0 and after==0
    if t:
        assert t==2 and other==(1,1)
        # Both singletons are saturated on these eight vertices. At a
        # minimum-codegree root every outside vertex needs two neighbors
        # among the six nonsingletons.
        slots = 7*(i+j) - (2*(i+j)+2*i*j-2)
        assert slots < 2*(22-8)
        print("minimum-root barrier", (i,j), "outside slots", slots, "needed", 28)
    print("maximal local G, shape", (t,i,j), "p before/after deletion", before, after)

# Normalize the surviving minimum root: A=0..4, B=5..9, missing 0--5.
# Each side has only 11 spare incidences. Among 12 outsiders some z sees
# <=1 vertex of the whole root. Swap sides so z sees no vertex of B.
A, B = tuple(range(5)), tuple(range(5,10))
z = 10
def mask(vertices):
    return sum(1<<v for v in vertices)
BM = mask(B)
base = [0]*22
def add(h,v,w):
    h[v] |= 1<<w
    h[w] |= 1<<v
for v,w in product(A,B):
    if (v,w)!=(0,5):
        add(base,v,w)
spare = [sum(7-base[v].bit_count() for v in side) for side in (A,B)]
assert sum(spare)<2*12
print("root spare incidences:",spare,"outsiders:",12)

# A 5+5 witness at v,z needs four vertices in N(v), each adjacent
# to four other vertices in N(z). At least one of the first four
# is ordinary on the opposite root side, hence has only two slots
# outside v's root side. This would require >=2 contacts of z there.
for S,T in ((A,B),(B,A)):
    for v in S:
        nbr = [w for w in T if base[v]>>w&1]
        eligible = nbr+list(range(11,11+7-len(nbr)))
        assert min(len(set(P)&set(T[1:])) for P in combinations(eligible,4))>=1
assert all(7-base[v].bit_count()==2 for v in A[1:]+B[1:])
# Thus for every root vertex not adjacent to z, a 5+5 witness is
# impossible; 3+7 is globally excluded by turn 1. Codegree <=1 is
# impossible, and codegree 2 requires precisely a two-singleton barrier.
assert all(t==0 for t,*_ in shapes(1))
assert all(t==0 or (t==2 and other==(1,1)) for t,i,j,other in shapes(2))

def forbidden37(h):
    full = Counter(n for n in h if n.bit_count()==7)
    return any(k>=2 and sum(1 for v,n in enumerate(h)
                             if not (M>>v&1) and (n&M).bit_count()>=6)>=3
               for M,k in full.items())

def options(a,anchors,Nz,seed):
    # a is ordinary in A and not adjacent to z. Its five B-neighbors
    # leave room for at most two common neighbors of a,z, both outside B.
    # Enumerate the complete forced eight-vertex footprint of its barrier;
    # the two barrier vertices need no forced edges.
    res = defaultdict(set)
    for p,q in combinations(Nz,2):
        pool = tuple(w for w in Nz if w not in (p,q))
        for t,i,j,other in shapes2:
            for L in combinations(pool,i-1):
                for R in combinations(B,j-1):
                    parts = ((a,)+L,(z,)+R,(p,),(q,))
                    h = seed.copy()
                    for C,D in combinations(parts,2):
                        for v,w in product(C,D):
                            if (v,w)!=(a,z):
                                add(h,v,w)
                    if h[z]!=mask(Nz) or h[0]>>5&1 or max(n.bit_count() for n in h)>7:
                        continue
                    if forbidden37(h):
                        continue
                    assert h[a]==BM|mask((p,q))
                    assert h[p].bit_count()==h[q].bit_count()==7
                    assert h[p]|(1<<p)==h[q]|(1<<q)
                    assert h[p]&BM==h[q]&BM==mask(R)
                    # No other anchor can use either singleton: its
                    # adjacency to that singleton would be an eighth edge.
                    assert not (h[p]|h[q]) & mask(w for w in anchors if w!=a)
                    res[mask((p,q))].add(mask(R))
    return res

shapes2 = [s for s in shapes(2) if s[0]==2]
final = 0
for contact in (None,0,1):  # none, exceptional A, ordinary A
    label = {None:"none",0:"exceptional",1:"ordinary"}[contact]
    pack_counts = {}
    for d in range(int(contact is not None),8):
        fixed = () if contact is None else (contact,)
        Nz = fixed + tuple(range(11,11+d-len(fixed)))
        seed = base.copy()
        for w in Nz:
            add(seed,z,w)
        anchors = [a for a in A[1:] if a!=contact]
        opts = [options(a,anchors,Nz,seed) for a in anchors]
        packs = [(0,())]
        for op in opts:
            packs = [(used|P,ps+(P,)) for used,ps in packs for P in op if not used&P]
        if not packs:
            continue
        pack_counts[d] = len(packs)
        hist = Counter()
        for used,ps in packs:
            # Verify rather than assume that the packed singletons are
            # six outsiders and that z has exactly one other neighbor.
            assert contact==1 and used==mask(Nz)^(1<<contact) and used.bit_count()==6
            for blocks in product(*(op[P] for op,P in zip(opts,ps))):
                # Every B vertex has <=3 slots outside A, so cannot touch
                # two disjoint singleton pairs. Each pair touches precisely
                # the B vertices in its enumerated R block.
                if any(U&V for U,V in combinations(blocks,2)):
                    continue
                covered = 0
                for U in blocks:
                    covered |= U
                hist[covered.bit_count()] += 1
                # An uncovered b has codegree <=1 with z: only contact
                # remains. Such a G edge cannot have a deletion witness.
                if covered==BM:
                    final += 1
        print("contact", label, "d(z)", d, "disjoint footprint projections by B coverage:", sorted(hist.items()))
    print("contact", label, "singleton packs by degree:", pack_counts)
print("5+5 root projections surviving all necessary witness checks:",final)
assert final==0
```
