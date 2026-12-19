```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b

def has_p6(A):
    def extend(v, available, length):
        if length == 6:
            return True
        choices = A[v] & available
        tail = available & ~A[v] & ~(1 << v)
        return any(extend(w, tail, length + 1) for w in bits(choices))
    return any(extend(i, ((1 << len(A)) - 1) ^ (1 << i), 1)
               for i in range(len(A)))

def append(A, m):
    j = len(A)
    return [a | (((m >> i) & 1) << j) for i,a in enumerate(A)] + [m]

H = [(1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6)]
rows = [m for m in range(1,64) if not has_p6(append(H,m))]
@lru_cache(None)
def options(m,t):
    A = append(H,m)
    return sum(1 << e for e in (0,1)
               if not has_p6(append(A,t | (e << 6))))

print("C6 allowed individual rows by cardinality:", sorted(Counter(m.bit_count() for m in rows).items()))
print("pair options (0 impossible, 1 nonedge only, 2 edge only, 3 both):",
      sorted(Counter(options(m,t) for m,t in combinations_with_replacement(rows,2)).items()))
P = [m for m in rows if m.bit_count()==2]
print("two-neighbor masks and option matrix:", P, [[options(m,t) for t in P] for m in P])

def partial(rr):
    A = H[:]
    for m in rr:
        A = append(A,m)
    B = A[:]
    for i,j in combinations(range(len(rr)),2):
        o = options(rr[i],rr[j])
        if not o:
            return None
        a,b = i+6,j+6
        if o==2:
            A[a] |= 1<<b
            A[b] |= 1<<a
        if o&2:
            B[a] |= 1<<b
            B[b] |= 1<<a
    return A,B

# Cops restricted to the anchor; robber gets all possible edges.
# For the universal test, a single vertex stands for all copies of its row;
# its pass includes every possible move between two copies of that row.
placements = list(combinations_with_replacement(range(6),3))
idx = {c:i for i,c in enumerate(placements)}
moves = [sorted({idx[tuple(sorted(d))] for d in product(*(list(bits(H[v]|(1<<v))) for v in c))})
         for c in placements]

def guard(A,B):
    full = (1<<len(B))-1
    N = [m|(1<<i) for i,m in enumerate(B)]
    S = [full & ~(A[a]|A[b]|A[c]|(1<<a)|(1<<b)|(1<<c)) for a,b,c in placements]
    rounds = 0
    while all(S):
        image = []
        for s in S:
            x = 0
            for v in bits(s):
                x |= N[v]
            image.append(x)
        T = S[:]
        for i,ds in enumerate(moves):
            for d in ds:
                T[i] &= image[d]
        if S==T:
            return ("kernel",rounds,min(s.bit_count() for s in S))
        S = T
        rounds += 1
    return ("win",rounds,placements[S.index(0)])

# In a universal abstraction two incompatible types may both appear as
# possible robber locations, but never give the robber an edge between them.
A = H[:]
for m in rows:
    A = append(A,m)
B = A[:]
for i,j in combinations(range(len(rows)),2):
    if options(rows[i],rows[j])&2:
        B[6+i] |= 1<<(6+j)
        B[6+j] |= 1<<(6+i)
print("universal C6 restricted-guard test:",guard(A,B))

sym = [tuple(sum(1<<((s*i+b)%6) for i in bits(m)) for m in P)
       for s in (-1,1) for b in range(6)]
def canonical(q):
    return min(tuple(q[P.index(m)] for m in p) for p in sym)

# All solutions: the three opposite-pair multiplicities determine the
# remaining multiplicities on the two parity triangles uniquely.
sol = set()
opposite = [(0,3),(1,4),(2,5)]
for mult in product(range(7),repeat=3):
    cap = [6]*6
    D = {}
    for (a,b),v in zip(opposite,mult):
        D[(1<<a)|(1<<b)] = v
        cap[a] -= v
        cap[b] -= v
    for tri in ((0,2,4),(1,3,5)):
        for a,b in combinations(tri,2):
            c = next(i for i in tri if i not in (a,b))
            num = cap[a]+cap[b]-cap[c]
            if num<0 or num%2:
                break
            D[(1<<a)|(1<<b)] = num//2
    if len(D)==9:
        q = tuple(D[m] for m in P)
        assert sum(q)==18 and all(sum(v for m,v in zip(P,q) if m>>i&1)==6 for i in range(6))
        sol.add(q)
orbits = sorted({canonical(q) for q in sol})
def small_possible_component(A,B):
    for h,m in enumerate(A):
        rem = ((1<<len(A))-1) & ~(m|(1<<h))
        # Unknown h-edges might delete part or all of a component. Only a
        # component containing a forced nonneighbor must remain nonempty.
        must = rem & ~B[h]
        while rem:
            seed = rem & -rem
            reach = frontier = seed
            while frontier:
                nxt = 0
                for v in bits(frontier):
                    nxt |= B[v]
                frontier = nxt & rem & ~reach
                reach |= frontier
            if (reach & must) and reach.bit_count()<10:
                return True
            rem &= ~reach
    return False

ledger = Counter()
for q in orbits:
    rr = [m for m,v in zip(P,q) for _ in range(v)]
    ab = partial(rr)
    if ab is None:
        reason = "incompatible"
    else:
        A,B = ab
        if max(x.bit_count() for x in A)>8:
            reason = "forced degree"
        elif small_possible_component(A,B):
            reason = "small antineighborhood component"
        else:
            g = guard(A,B)
            reason = ("anchor guard",g[0],g[1])
            if g[0]!="win":
                print("unresolved equality orbit:",q,g)
    ledger[str(reason)] += 1
print("n=24, Delta<=8 C6 equality: labeled multisets, D6 orbits, exclusions:",
      len(sol),len(orbits),sorted(ledger.items()))

# Independent biclique branch: both sides may have arbitrary internal edges.
# This upper bound charges only mandatory cross edges and one attachment
# per outside vertex, so internal edges cannot invalidate an exclusion.
def shapes(n,d):
    return [(a,b) for a in range(1,d+1) for b in range(a,d+1)
            if a+b<=n and (d+1)*(a+b)-2*a*b>=n]
for d in range(4,14):
    sh = shapes(24,d)
    print("order 24 biclique capacity, Delta",d,":",len(sh),sh if d<=6 else "")
for n in (22,23,24):
    print("outer Delta 5, n",n,shapes(n,5))
print("saturated K1,5: every vertex outside N[center] meets a leaf;",
      "inner Delta<=4, max orders from biclique/C6:",
      max(5*(a+b)-2*a*b for a in range(1,5) for b in range(a,5)),3*4)
```
