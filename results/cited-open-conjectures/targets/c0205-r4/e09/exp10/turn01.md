```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from array import array
from math import prod

def run():
    A = (86,169,312,564,45,30,1173,2154,3649,3458,2881,1922)
    V = range(12)
    full = (1 << 12) - 1
    def mask(it):
        return sum(1 << x for x in it)
    def transpose(rows):
        return [mask(u for u,r in enumerate(rows) if r >> v & 1)
                for v in range(len(rows))]
    def reach(rows, u, allowed):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            new = rows[b.bit_length()-1] & allowed & ~seen
            todo = (todo ^ b) | new
            seen |= new
        return seen

    AT = transpose(A)
    Q = mask(u for u in V if A[u].bit_count() > 4)
    P = mask(v for v in V if AT[v].bit_count() > 4)
    H = [(u,v) for u in V for v in V
         if Q >> u & P >> v & A[u] >> v & 1]
    assert len(H) == 10 and (P ^ Q) == full and not P & Q
    fixed = list(A)
    for u,v in H:
        fixed[u] ^= 1 << v
    perms = list(permutations(range(3)))
    print("Heavy arc order:", H, "base (in,out):",
          sorted(Counter((AT[v].bit_count(), A[v].bit_count()) for v in V).items()),
          flush=True)

    # A box is a product of ten allowed permutation sets, six bits per set.
    # Split assignments 5+5: each left assignment indexes a bitset of right assignments.
    digits = list(product(range(6), repeat=5))
    N = len(digits)
    allright = (1 << N) - 1
    halfmask = (1 << 30) - 1
    values = [tuple(p for p in range(6) if m >> p & 1) for m in range(64)]
    basis = []
    for j in range(5):
        one = [mask(i for i,d in enumerate(digits) if d[j] == p) for p in range(6)]
        basis.append([sum(one[p] for p in values[m]) for m in range(64)])
    def pack(ms):
        return sum(m << (6*j) for j,m in enumerate(ms))
    @lru_cache(4096)
    def right(m):
        r = allright
        for j in range(5):
            r &= basis[j][(m >> (6*j)) & 63]
        return r
    @lru_cache(1024)
    def left(m):
        dom = [values[(m >> (6*j)) & 63] for j in range(5)]
        return array('H', (((((a*6+b)*6+c)*6+d)*6+e)
                           for a,b,c,d,e in product(*dom)))
    active = [allright] * N
    def apply(boxes, forbid=False):
        grouped = {}
        for box in boxes:
            m = box & halfmask
            grouped[m] = grouped.get(m, 0) | right(box >> 30)
        covered = [0] * N
        for m,r in grouped.items():
            for i in left(m):
                covered[i] |= r
        for i,c in enumerate(covered):
            active[i] &= ~c if forbid else c
        return sum(x.bit_count() for x in active)

    # Four distinct channels, each used once between a Q-only prefix and
    # a P-only suffix. Test disjointness exactly by the three-vertex cuts.
    bans = set()
    bypass_counts = []
    for i,(u,v) in enumerate(H):
        live = []
        for S in combinations(set(V)-{u,v}, 3):
            allowed = full ^ mask(S)
            x = reach(A, u, allowed & Q)
            y = reach(AT, v, allowed & P)
            live.append(mask(j for j,(s,t) in enumerate(H)
                             if j != i and x >> s & y >> t & 1))
        count = 0
        for F in combinations([j for j in range(10) if j != i], 4):
            f = mask(F)
            if all(f & l for l in live):
                bans.add(f | (1 << i))
                count += 1
        bypass_counts.append(count)
    bypass_boxes = set()
    for f in bans:
        for a,b in product(range(3), repeat=2):
            m = mask(p for p in range(6) if perms[p][a] == b)
            bypass_boxes.add(pack(m if f >> j & 1 else 63 for j in range(10)))
    remaining = apply(bypass_boxes, forbid=True)
    print("One-channel four-bypass packs per heavy arc:", bypass_counts,
          "distinct forbidden five-channel sets:", len(bans),
          "assignments after bypass filter:", remaining, "of", 6**10, flush=True)
    if not remaining:
        return

    # Enumerate (X,S,Y) exactly, sheet by sheet. In a witness there can
    # be no fixed X->Y arc. All other crossing decisions depend on just
    # one heavy permutation each and therefore give an exact product box.
    out = [0] * (full+1)
    for x in range(1,full+1):
        bit = x & -x
        out[x] = out[x ^ bit] | fixed[bit.bit_length()-1]
    local = [[] for _ in range(4)]
    for s in range(4):
        for S in combinations(V,s):
            keep = full ^ mask(S)
            x = keep
            while True:
                y = keep ^ x
                if not out[x] & y:
                    local[s].append((x,y))
                if not x:
                    break
                x = (x-1) & keep
    # tab[tail sheets in X, head sheets in Y] gives permutations with
    # zero crossings, and those whose only crossing starts on sheet zero.
    tab = {}
    for x,y in product(range(8),repeat=2):
        z = w = 0
        for p,pi in enumerate(perms):
            cross = mask(a for a in range(3) if x >> a & y >> pi[a] & 1)
            if cross == 0:
                z |= 1 << p
            elif cross == 1:
                w |= 1 << p
        tab[x,y] = z,w
    witness = [set() for _ in H]
    disconnected = set()
    cuts = 0
    tails = sorted(set(u for u,v in H))
    heads = sorted(set(v for u,v in H))
    for k0 in range(4):
        for k1 in range(4-k0):
            k2 = 3-k0-k1
            for (x0,y0),(x1,y1),(x2,y2) in product(local[k0],local[k1],local[k2]):
                if not (x0|x1|x2) or not (y0|y1|y2):
                    continue
                cuts += 1
                tx = {u: ((x0>>u)&1) + 2*((x1>>u)&1) + 4*((x2>>u)&1)
                      for u in tails}
                hy = {v: ((y0>>v)&1) + 2*((y1>>v)&1) + 4*((y2>>v)&1)
                      for v in heads}
                zw = [tab[tx[u],hy[v]] for u,v in H]
                zeros = sum(z == 0 for z,w in zw)
                if zeros > 1:
                    continue
                base = pack(z for z,w in zw)
                if not zeros:
                    disconnected.add(base)
                for i,(z,w) in enumerate(zw):
                    if w and (not zeros or z == 0):
                        witness[i].add(base ^ ((z ^ w) << (6*i)))
    print("Local cut counts by |S|:", list(map(len,local)),
          "joint fixed-arc-compatible cuts with |S|=3:", cuts,
          "raw witness box counts:", list(map(len,witness)), flush=True)

    # Removing a box contained in another does not change their union.
    def maximal(boxes):
        kept = []
        postings = [0]*60
        for x in sorted(boxes,key=lambda t:(-t.bit_count(),t)):
            possible = (1 << len(kept))-1
            v = x
            while v and possible:
                b = v & -v
                possible &= postings[b.bit_length()-1]
                v ^= b
            if possible:
                continue
            idx = 1 << len(kept)
            kept.append(x)
            v = x
            while v:
                b = v & -v
                postings[b.bit_length()-1] |= idx
                v ^= b
        return kept
    W = [maximal(ws) for ws in witness]
    print("Maximal witness box counts (tail sheet 0):", list(map(len,W)), flush=True)

    rotations = []
    for r in range(3):
        mapping = [perms.index(tuple((pi[(a-r)%3]+r)%3 for a in range(3)))
                   for pi in perms]
        rotations.append([mask(mapping[p] for p in values[m]) for m in range(64)])
    def rotate(box,r):
        return pack(rotations[r][(box >> (6*j)) & 63] for j in range(10))
    def volume(box):
        return prod(((box >> (6*j)) & 63).bit_count() for j in range(10))
    order = sorted(range(10), key=lambda i:(sum(map(volume,W[i])),i))
    for i in order:
        counts = []
        for a in range(3):
            remaining = apply(rotate(b,a) for b in W[i])
            counts.append(remaining)
            if not remaining:
                break
        print("After requiring a unique-crossing cut for", H[i],
              "on successive tail sheets 0,1,2:", counts, flush=True)
        if not remaining:
            print("EXCLUDED: no assignment can supply all required heavy-arc cuts.")
            return

    candidates = apply(maximal(disconnected), forbid=True)
    print("After excluding every zero-crossing cut:", candidates, flush=True)
    if not candidates:
        print("EXCLUDED: all assignments with the required witnesses fail connectivity.")
        return

    i = next(i for i,r in enumerate(active) if r)
    j = (active[i] & -active[i]).bit_length()-1
    assignment = digits[i] + digits[j]
    rows = [0]*36
    lifted_heavy = []
    for a in range(3):
        for u in V:
            rows[12*a+u] = fixed[u] << (12*a)
        for t,(u,v) in enumerate(H):
            U,VV = 12*a+u, 12*perms[assignment[t]][a]+v
            rows[U] |= 1 << VV
            lifted_heavy.append((U,VV))
    rev = transpose(rows)
    full36 = (1<<36)-1
    dels = [mask(S) for k in range(4) for S in combinations(range(36),k)]
    for s in dels:
        keep = full36 ^ s
        root = (keep & -keep).bit_length()-1
        assert reach(rows,root,keep) == reach(rev,root,keep) == keep
    seps = []
    for u,v in lifted_heavy:
        rows[u] ^= 1 << v
        s = next(s for s in dels if not (s >> u & 1 or s >> v & 1)
                 and not (reach(rows,u,full36^s) >> v & 1))
        rows[u] ^= 1 << v
        seps.append((u,v,tuple(x for x in range(36) if s >> x & 1)))
    deg = [(rev[v].bit_count(),rows[v].bit_count()) for v in range(36)]
    assert (4,4) not in deg and all(min(d) >= 4 for d in deg)
    assert set(lifted_heavy) == {(u,v) for u in range(36) for v in range(36)
                                 if rows[u] >> v & 1 and deg[u][1]>4 and deg[v][0]>4}
    print("VERIFIED permutations:", [perms[p] for p in assignment],
          "rows:", rows, "degree counts:", sorted(Counter(deg).items()),
          "connectivity deletion checks:", len(dels), "heavy separators:", seps)

run()
```
