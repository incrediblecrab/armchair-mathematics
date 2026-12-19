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
O}GWOKB?G?_A?A_?o?J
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
graphs[21] = 'O}GWOKB?G?_A?A?A_?o?J'
V = range(16)
F = (1 << 16) - 1
def vs(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def decode(g):
    assert len(g) == 21 and g[0] == 'O'
    bits = iter(''.join(f'{ord(c)-63:06b}' for c in g[1:]))
    H = [0]*16
    for j in V:
        for i in range(j):
            if next(bits) == '1':
                H[i] |= 1 << j
                H[j] |= 1 << i
    assert all(x.bit_count() == 3 for x in H)
    return H

def reach(G, alive, x):
    todo = seen = 1 << x
    while todo:
        b = todo & -todo
        new = G[b.bit_length()-1] & alive & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

deletions = [sum(1<<v for v in S) for k in range(3) for S in combinations(V,k)]
parts = [(sum(1<<v for v in T),T) for T in combinations(V,8) if T[0]==0]
P = np.array(list(permutations(range(8))),dtype=np.uint8)
ALL = (1 << len(P))-1
hit = []
for i in range(8):
    a = [0]
    for j in range(8):
        s = int.from_bytes(np.packbits(P[:,i]==j,bitorder="little").tobytes(),"little")
        a += [z | s for z in a]
    hit.append(a)

@lru_cache(maxsize=16384)
def avoid(I,J):
    if not I or not J:
        return ALL
    if I.bit_count()+J.bit_count() > 8:
        return 0
    b = I & -I
    return hit[b.bit_length()-1][255 ^ J] & avoid(I ^ b,J)

pack = [bytes(sum(((x>>v)&1)<<i for i,v in enumerate(vs(m))) for x in range(256))
        for m in range(256)]
def project(m):
    a,b = pack[m & 255],pack[m >> 8]
    shift = (m & 255).bit_count()
    return lambda x: a[x & 255] | b[x >> 8] << shift

stats = {q:Counter() for q in (4,6)}
minfail = {4:138,6:138}
num_best = Counter()
examples = {}
color_bound = Counter()
for g in graphs:
    H = decode(g)
    sep = [0]*16
    groups = []
    for S in deletions:
        alive = unseen = F ^ S
        comps,unions = [],[0]
        while unseen:
            x = (unseen & -unseen).bit_length()-1
            c = reach(H,unseen,x)
            unseen ^= c
            comps.append(c)
            unions += [l | c for l in unions]
        if len(comps) == 1:
            continue
        for c in comps:
            for x in vs(c):
                sep[x] |= alive ^ c
        groups.append((comps,[(l,alive^l) for l in unions[1:-1]]))
    components = sorted({c for cs,_ in groups for c in cs},key=int.bit_count)
    minimal = []
    for c in components:
        if not any((c & d)==d for d in minimal):
            minimal.append(c)
    minq = 25
    for tm,T in parts:
        hm = F ^ tm
        q = sum((H[x] & hm).bit_count() for x in T)
        # A surviving component with no tail cannot send an arc; one
        # with no head cannot receive one, regardless of the matching.
        mixed = all(c & tm and c & hm for c in minimal)
        if mixed:
            minq = min(q,minq)
        if q not in stats:
            continue
        st = stats[q]
        st['partitions'] += 2
        if mixed:
            st['mixed_partitions'] += 2
        pt,ph = project(tm),project(hm)
        U = ALL
        for i,x in enumerate(T):
            U &= hit[i][ph(sep[x])]
        if not U:
            continue
        st['partitions_with_matching'] += 2
        count = 2*U.bit_count()
        st['separable_matchings'] += count
        if mixed:
            st['separable_matchings_on_mixed_partitions'] += count

        forced = sum(any(not (c & tm) or not (c & hm) for c in cs) for cs,_ in groups)
        if forced > minfail[q]:
            continue
        planes = []
        for cs,cuts in groups:
            if any(not (c & tm) or not (c & hm) for c in cs):
                continue
            fail = 0
            for L,R in cuts:
                fail |= avoid(pt(L),ph(R))
            carry = U & fail
            if carry == U:
                forced += 1
                continue
            j = 0
            while carry:
                if j == len(planes):
                    planes.append(carry)
                    break
                planes[j],carry = planes[j]^carry,planes[j]&carry
                j += 1
        z = U
        nfail = forced
        for j in reversed(range(len(planes))):
            better = z & ~planes[j]
            if better:
                z = better
            else:
                nfail += 1<<j
        if nfail > minfail[q]:
            continue
        if nfail < minfail[q]:
            minfail[q] = nfail
            num_best[q] = 0
            B = tuple(vs(hm))
            pi = P[(z & -z).bit_length()-1]
            examples[q] = (g,[(x,B[int(j)]) for x,j in zip(T,pi)])
        num_best[q] += 2*z.bit_count()
    color_bound[minq] += 1

print("Minimum crossing size making every separated component mixed,"
      " histogram across backbones:",sorted(color_bound.items()))
for q in (4,6):
    print("q",q,dict(stats[q]),"minimum failed deletions",minfail[q],
          "matchings attaining minimum",num_best[q])
    assert stats[q]['separable_matchings'] == {4:10395264,6:49605588}[q]
    g,M = examples[q]
    D = decode(g)
    for x,y in M:
        D[x] |= 1<<y
    failures = []
    for S in deletions:
        alive = F ^ S
        for x in vs(alive):
            L = reach(D,alive,x)
            if L != alive:
                R = alive ^ L
                assert not any(D[u] & R for u in vs(L))
                failures.append((S,L,R))
                break
    assert len(failures) == minfail[q] > 0
    print("closest example",g,"M",M,"row masks",D,
          "intact checks passed",137-len(failures),
          "failed checks (S,L,R masks; zero arcs L->R)",failures)
```
