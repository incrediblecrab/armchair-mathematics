```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import numpy as np

graphs = """O}KGGKA?W@_@?@?@??W?F
O}KGGKB?G?_B?A?@??W?F
O}KGGGB?gA_@?@?@??W?F
O}KGGGB?o@_@?@?@??W?F
O}KGGGA?_A?G?K?K_@_?X
O}KGGGA?gB_G?@?@??W?F
O}KGGKB?G?_A?A?A??w?M
O}KGGKB?G?_A?A?A_?o?J
O}KGGKB?G?_A?B?A??g?F
O}KGGKA?O@?D?C?C_@_?F
O}GWWC@?W@?B?A?@??W?F
O}KGGKA?W@?B?A?@??W?F
O}GWWC@?O@?D?C?C_@_?F
O}GWWC@?O@_D?C?@??W?F
O}GWWC@?O@_E?A?@??W?F
O}KGGGA?gA?G?M?A??g?J
O}KGGGB?gA?B?A?@??W?F
O}KGGGB?o@?B?A?@??W?F
O}KGGKA?O@_D?C?@??W?F
O}KGGKA?O@_E?A?@??W?F
O}GWOKB?G?_A?A?A??w?M
O}GWOKB?G?_A?A?A_?o?J
O}GWOKB?G?_A?B?A??g?F
O}GWWC@?W@?A?A?A??w?M
O}GWWC@?W@?A?A?A_?o?J
O}GWWC@?W@?A?B?A??g?F
O}KGGGA?_A?G?I?I_A_?h
O}KGGKA?W@?A?A?A??w?M
O}KGGKA?W@?A?A?A_?o?J
O}KGGKA?W@?A?B?A??g?F
O}GOOSF@??_A?A?A??w?M
O}GOOSF@??_A?A?A_?o?J""".split()
scores = [60]*2 + [58]*2 + [57]*5 + [42] + [40]*2 + [38]*8 + [37]*10 + [35]*2
V = range(16)
F = 65535
def members(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def decode(g):
    assert ord(g[0])-63 == 16 and len(g) == 21
    bits = iter(''.join(f'{ord(c)-63:06b}' for c in g[1:]))
    H = [0]*16
    for j in V:
        for i in range(j):
            if next(bits) == '1':
                H[i] |= 1 << j
                H[j] |= 1 << i
    assert all(x.bit_count() == 3 for x in H)
    return H

deletions = [0]+[1<<v for v in V]+[(1<<u)|(1<<v) for u,v in combinations(V,2)]
def reach(G, allowed, start):
    todo = 1 << start
    seen = todo
    while todo:
        b = todo & -todo
        new = G[b.bit_length()-1] & allowed & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def cuts(G):
    for S in deletions:
        alive = unseen = F ^ S
        unions = [0]
        while unseen:
            c = reach(G, unseen, (unseen & -unseen).bit_length()-1)
            unseen ^= c
            unions += [x | c for x in unions]
        for L in unions[1:-1]:
            yield L, alive ^ L

# A bit represents one of 8! bijections, in itertools.permutations order.
P = np.array(list(permutations(range(8))), dtype=np.uint8)
ALL = (1 << len(P))-1
hit = []
for i in range(8):
    single = [int.from_bytes(np.packbits(P[:,i] == j, bitorder='little').tobytes(),
                             'little') for j in range(8)]
    row = [0]
    for j in range(8):
        row += [m | single[j] for m in row]
    assert row[-1] == ALL
    hit.append(row)

@lru_cache(maxsize=10000)
def avoid(I,J):
    # Permutations with no matching arc from local tail set I to head set J.
    if not I or not J:
        return ALL
    if I.bit_count()+J.bit_count() > 8:
        return 0
    b = I & -I
    return hit[b.bit_length()-1][255 ^ J] & avoid(I ^ b,J)

small = [tuple(members(i)) for i in range(256)]
pack = [bytes(sum(((x>>v)&1)<<i for i,v in enumerate(small[m])) for x in range(256))
        for m in range(256)]
def projection(bank):
    a,b = pack[bank & 255],pack[bank >> 8]
    shift = (bank & 255).bit_count()
    return lambda x: a[x & 255] | (b[x >> 8] << shift)

def histogram(U, predicates):
    bins = {0:U}
    for w in predicates:
        nxt = {}
        for j,x in bins.items():
            y = x & w
            if y:
                nxt[j+1] = nxt.get(j+1,0) | y
            if x != y:
                nxt[j] = nxt.get(j,0) | (x ^ y)
        bins = nxt
    return bins

# Fix 0 as a tail. Reversing the entire digraph gives the omitted half,
# preserving q and both blocker counts. Counters below restore both halves.
partitions = []
for C in combinations(range(1,16),7):
    T = (0,)+C
    tm = sum(1<<v for v in T)
    hm = F ^ tm
    partitions.append((T,tuple(members(hm)),tm,hm))

stages = {q:Counter() for q in (4,6)}
match_hist = {q:Counter() for q in stages}
record_r = {q:-1 for q in stages}
back_hist = {q:Counter() for q in stages}
examples = {}
for idx,(g,score) in enumerate(zip(graphs,scores,strict=True)):
    H = decode(g)
    C = list(cuts(H))
    assert len({F^(L|R) for L,R in C if (F^(L|R)).bit_count()==2}) == score
    separable = [0]*16
    for L,R in C:
        for v in members(L):
            separable[v] |= R
    assert all(not (H[v] & separable[v]) for v in V)
    edgecuts = {}
    local = Counter()
    for T,B,tm,hm in partitions:
        q = sum((H[x] & hm).bit_count() for x in T)
        if q not in stages:
            continue
        st = stages[q]
        st['partitions'] += 2
        pt,ph = projection(tm),projection(hm)
        U = ALL
        for i,x in enumerate(T):
            U &= hit[i][ph(separable[x])]
            if not U:
                break
        if not U:
            continue
        st['separable_matchings'] += 2*U.bit_count()

        # For each deletion and each directed cut of its backbone components,
        # at least one matching arc must cross. An intact matching arc at
        # tail i is critical iff removing just that tail's contribution can
        # empty one such cut.
        projected = {(pt(L),ph(R)) for L,R in C}
        for I,J in projected:
            U &= ~avoid(I,J)
            if not U:
                break
        if not U:
            continue
        st['strong_matchings'] += 2*U.bit_count()
        local['strong'] += 2*U.bit_count()
        blocked = [0]*8
        for I,J in projected:
            if I.bit_count()+J.bit_count() <= 9:
                for i in small[I]:
                    blocked[i] |= avoid(I ^ (1<<i),J)
        levels = histogram(U,blocked)
        for r,z in levels.items():
            match_hist[q][r] += 2*z.bit_count()
        r = max(levels)
        local['max_matching_blockers'] = max(local['max_matching_blockers'],r)
        if r < record_r[q]:
            continue
        if r > record_r[q]:
            record_r[q] = r
            back_hist[q].clear()
            examples.pop(q,None)
        W = levels[r]
        heavy = []
        for x in T:
            for y in members(H[x] & hm):
                if (x,y) not in edgecuts:
                    K = H.copy()
                    K[x] ^= 1 << y
                    K[y] ^= 1 << x
                    # The surviving reverse arc y->x does not leave L.
                    edgecuts[x,y] = [(L,R) for L,R in cuts(K)
                                     if L>>x & 1 and R>>y & 1]
                witness = 0
                for L,R in edgecuts[x,y]:
                    witness |= avoid(pt(L),ph(R))
                    if W & ~witness == 0:
                        break
                heavy.append(witness)
        assert len(heavy) == q
        buckets = histogram(W,heavy)
        for b,z in buckets.items():
            back_hist[q][b] += 2*z.bit_count()
        b = max(buckets)
        if q not in examples or b > examples[q][0]:
            z = buckets[b]
            pi = P[(z & -z).bit_length()-1]
            M = [(x,B[int(j)]) for x,j in zip(T,pi)]
            examples[q] = (b,g,M)
    print("backbone",idx+1,score,dict(local),flush=True)

for q in stages:
    print("q =",q,"stages",dict(stages[q]),"matching blocker histogram",
          sorted(match_hist[q].items()),"backbone blocker histogram conditional on r =",
          record_r[q],sorted(back_hist[q].items()))
    assert sum(match_hist[q].values()) == stages[q]['strong_matchings']
    assert sum(back_hist[q].values()) == match_hist[q][record_r[q]]
    if q not in examples:
        continue
    b,g,M = examples[q]
    D = decode(g)
    for x,y in M:
        D[x] |= 1<<y
    rev = [sum(1<<x for x in V if D[x]>>y & 1) for y in V]
    for S in deletions:
        a = F ^ S
        v = (a & -a).bit_length()-1
        assert reach(D,a,v) == reach(rev,a,v) == a
    cert,removable = {},[]
    for x in V:
        for y in members(D[x]):
            K = D.copy()
            K[x] ^= 1<<y
            for S in deletions:
                if S & ((1<<x)|(1<<y)):
                    continue
                L = reach(K,F ^ S,x)
                if not L>>y & 1:
                    R = F ^ S ^ L
                    assert [(u,v) for u in members(L) for v in members(D[u]&R)] == [(x,y)]
                    cert[x,y] = (L,S,R)
                    break
            else:
                removable.append((x,y))
    assert sum(e in cert for e in M) == record_r[q]
    assert len(cert) == 48-q+b+record_r[q]
    degrees = [(rev[x].bit_count(),D[x].bit_count()) for x in V]
    assert Counter(degrees) == {(3,4):8,(4,3):8}
    print("verified example:",g,"matching",M,"row masks",D,"degree pairs",degrees,
          "intact",len(deletions),"critical",len(cert),"removable",removable)
    if not removable:
        print("SOLE-CROSSING CERTIFICATE (arc: (L,S,R) masks)",cert)
```
