```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from math import comb

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def components(A, mask):
    while mask:
        q = seen = mask & -mask
        while q:
            b = q & -q
            q ^= b
            new = A[b.bit_length()-1] & mask & ~seen
            q |= new
            seen |= new
        yield seen
        mask ^= seen

def copwin(C, m):
    while m & (m-1):
        for v in bits(m):
            nv = C[v] & m
            if any(not (nv & ~C[u]) for u in bits(nv ^ (1 << v))):
                m ^= 1 << v
                break
        else:
            return False
    return True

def two_cop_win(C, m):
    vs = list(bits(m))
    if any((C[a] | C[b]) & m == m for a,b in combinations_with_replacement(vs,2)):
        return True
    pairs = list(combinations_with_replacement(vs,2))
    ids = {p:i for i,p in enumerate(pairs)}
    moves = [sorted({ids[(min(u,v),max(u,v))]
                     for u in bits(C[a]&m) for v in bits(C[b]&m)})
             for a,b in pairs]
    safe = [m & ~(C[a] | C[b]) for a,b in pairs]
    W = safe[:]
    while True:
        halo = []
        for s in W:
            h = 0
            for v in bits(s):
                h |= C[v] & m
            halo.append(h)
        U = []
        for r,js in zip(safe,moves):
            for j in js:
                r &= halo[j]
                if not r:
                    # An opening that forces capture for every robber start.
                    return True
            U.append(r)
        if W == U:
            return False
        W = U

def max_component_cops(A):
    C = [a | (1 << v) for v,a in enumerate(A)]
    ans = 1
    for m in components(A,(1 << len(A))-1):
        if not copwin(C,m):
            if not two_cop_win(C,m):
                return 3  # Means "at least 3"; never assume an upper bound here.
            ans = 2
    return ans

def p6(A):
    def go(v,m,d):
        opts = A[v] & m
        if d == 1:
            return bool(opts)
        rest = m & ~A[v] & ~(1 << v)
        return any(go(w,rest,d-1) for w in bits(opts))
    return any(go(v,((1 << len(A))-1) ^ (1 << v),5) for v in range(len(A)))

def edge(A,a,b):
    A[a] |= 1 << b
    A[b] |= 1 << a

ring = [(1 << ((v-1)%6)) | (1 << ((v+1)%6)) for v in range(6)]

# Finish the modular subcase even when there are no all-pair survivors.
blocks = [[v] for v in range(6)] + [list(range(6,10)), list(range(10,15)), list(range(15,21))]
bm = [sum(1 << v for v in b) for b in blocks]
def expansion(Q):
    A = [0]*21
    for i,B in enumerate(blocks):
        out = sum(bm[j] for j in bits(Q[i]))
        for h,v in enumerate(B):
            A[v] = out
            if len(B)>1:
                A[v] |= (1 << B[h-1]) | (1 << B[(h+1)%len(B)])
    return A

quotient_counts = Counter()
modular_eligible = Counter()
for rows in product(*[[s for s in range(64) if not s & ((1<<i)|(1<<(i+3)))] for i in range(3)]):
    for joins in range(8):
        Q = ring[:] + [0]*3
        for i,s in enumerate(rows,6):
            for v in bits(s):
                edge(Q,i,v)
        for h,(a,b) in enumerate(combinations(range(6,9),2)):
            if (joins>>h)&1:
                edge(Q,a,b)
        if next(components(Q,511)) != 511:
            continue
        path = p6(Q)
        qc = max_component_cops(Q)
        quotient_counts[(path,qc)] += 1
        if path:
            continue
        A = expansion(Q)
        C = [a | (1<<v) for v,a in enumerate(A)]
        F = (1<<21)-1
        if any((C[a]|C[b]|C[c]) == F for a,b,c in combinations(range(21),3)):
            continue
        passes = sum(any(not copwin(C,m) for m in components(A,F & ~(C[a]|C[b])))
                     for a,b in combinations(range(21),2))
        modular_eligible[(passes,max_component_cops(A))] += 1
print("MODULES raw",2**15,"connected_quotients_by_(contains_P6,cop_number)",dict(quotient_counts),
      "eligible_expansions_by_(distinct_pair_passes,cop_number)",sorted(modular_eligible.items()),
      flush=True)
assert sum(v for (p,c),v in quotient_counts.items() if not p)==2748
assert sum(modular_eligible.values())==15

# Certify ALL three-extra-vertex extensions of the explicit planted Petersen
# seed from turn 3, not just false twins. Guards 6 and 8 have the same old
# neighbors. Deleting either's closed neighborhood leaves C6 + the other
# guard vertex as an isolate. Check this directly against the seed.
seed = list(map(lambda x:int(x,16),
    "7c22 1f8005 28a 7c14 1f8028 291 1ffe80 164 1ffe80 164 4949 1549 2949 5149 2549 110152 28152 50152 a0152 140152 88152".split()))
for g,h in ((6,8),(8,6)):
    R = ((1<<21)-1) & ~(seed[g] | (1<<g))
    assert R == 63 | (1<<h)
    assert [a & R for a in seed[:6]] == ring and not (seed[h] & R)

# If either guard has a new neighbor, use that guard: the residual is
# C6 + an old isolate extended by at most two arbitrary vertices. Otherwise
# the isolate is still isolated, and the rest is C6 extended by at most
# three arbitrary vertices. No P6-freeness is needed for this upper bound.
def exhaustive_residual(old_isolate, extras):
    base = 6 + int(old_isolate)
    dr = [[sum(1 << ((d*v+s)%6) for v in bits(m & 63)) | (m & ~63)
           for m in range(1<<base)] for d in (-1,1) for s in range(6)]
    todo = set(combinations_with_replacement(range(1<<base),extras))
    hist = Counter()
    reps = 0
    xt = list(combinations(range(extras),2))
    while todo:
        rows = todo.pop()
        orbit = {tuple(sorted(t[v] for v in rows)) for t in dr}
        todo.difference_update(orbit)
        weight = len(orbit)*len(set(permutations(rows)))
        # Every row relabeling permutes the full collection of join masks,
        # so the aggregate over all join masks has this multiplicity.
        B = ring[:] + [0]*(int(old_isolate)+extras)
        for j,r in enumerate(rows,base):
            for v in bits(r):
                edge(B,j,v)
        for joins in range(1<<len(xt)):
            A = B[:]
            for i,(a,b) in enumerate(xt):
                if (joins>>i)&1:
                    edge(A,base+a,base+b)
            c = max_component_cops(A)
            if c>=3:
                print("OBSTRUCTION residual needs >=3",old_isolate,extras,rows,joins,A,flush=True)
                raise AssertionError("guard upper bound not certified")
            hist[c] += weight
            reps += 1
    expected = 1 << (base*extras + comb(extras,2))
    assert sum(hist.values()) == expected
    print("RESIDUAL base", "C6+K1" if old_isolate else "C6",
          "extras",extras,"labeled_assignments",expected,"evaluated_after_row_symmetry",reps,
          "by_max_component_cop_number",dict(sorted(hist.items())),flush=True)

for old_isolate,limit in [(False,3),(True,2)]:
    for extras in range(limit+1):
        exhaustive_residual(old_isolate,extras)

print("CERTIFIED: every connected 24-vertex extension of seed21 has c<=3,",
      "over all",1 << 66,"labeled edge assignments before connectivity or P6 filtering.",
      "A guard at 6 or 8 suffices with two mobile cops.",flush=True)
```
