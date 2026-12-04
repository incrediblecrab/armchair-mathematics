```python
from itertools import combinations, permutations
from collections import Counter
from math import comb

# Four fixed inputs; develop the other twelve under target PSL(2,11).
# Test independent source charts on its two ordered-triple orbits, first
# for whole PGammaL packets, then for three PSL(2,8) translates per fiber.
def table(p):
    return bytes.maketrans(bytes(range(len(p))), bytes(p))

def closure(n, gens):
    gs = list(map(table, gens))
    e = bytes(range(n))
    seq, seen = [e], {e}
    for p in seq:
        for g in gs:
            q = p.translate(g)
            if q not in seen:
                seq.append(q)
                seen.add(q)
    return seq

def parity(p):
    return sum(a > b for a,b in combinations(p,2)) % 2

def mul(a,b):
    v = 0
    while b:
        if b & 1: v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v

g9 = [[x^1 for x in range(8)]+[8], [mul(2,x) for x in range(8)]+[8],
      [8]+[next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)]+[0],
      [mul(x,x) for x in range(8)]+[8]]
K = closure(12, [[(x+1)%11 for x in range(11)]+[11],
                 [11]+[-pow(x,-1,11)%11 for x in range(1,11)]+[0]])
assert len(K)==660 and not any(map(parity,K))
I = bytes(range(12))
base, remaining, norm = [], [], {}
for u in permutations(I,3):
    u = bytes(u)
    if u in norm: continue
    j = len(base)
    base.append(u)
    rem = bytes(x for x in I if x not in u)
    remaining.append(rem)
    for k in K:
        key = bytes(k[x] for x in u)
        assert key not in norm
        trans = bytes.maketrans(bytes(k[x] for x in rem), bytes(range(9)))
        norm[key] = (j,trans)
assert len(base)==2 and len(norm)==1320
swaps = []
for i,j in combinations(I,2):
    t = bytearray(I)
    t[i],t[j] = t[j],t[i]
    swaps.append(bytes(t))
def right_cell(p):
    j,tr = norm[p[:3]]
    return j,p[3:].translate(tr)

def experiment(split):
    H = closure(9, g9[:3] if split else g9)
    copies = 3 if split else 1
    assert len(H)*copies == 1512 and not any(map(parity,H))
    # Cells are H-left cosets, encoded on the nine ranked tail images.
    find, rep, tables = {}, [], []
    for r in permutations(range(3,9)):
        p = bytes((0,1,2)+r)
        if p in find: continue
        i = len(rep)
        rep.append(p)
        tr = table(p)
        tables.append(tr)
        for h in H: find[h.translate(tr)] = i
    N = len(rep)
    assert len(find)==362880 and N*len(H)==362880
    def cell(p):
        j,r = right_cell(p)
        return j*N + find[r]

    seeds, shadows, masks, signs = [], [], [], []
    for j in range(2):
        for r in rep:
            p = base[j] + bytes(remaining[j][i] for i in r)
            tr = table(p)
            a = sorted({cell(t.translate(tr)) for t in swaps})
            seeds.append(p)
            # Since T H p K = H T p K and the target acts freely on
            # prefixes, 66 distinct cells is necessary AND sufficient.
            shadows.append(a if len(a)==66 else [])
            masks.append(sum(1<<v for v in a) if len(a)==66 else 0)
            signs.append(parity(p))
    good = [[ [i for i in range(j*N,(j+1)*N) if masks[i] and signs[i]==sign]
              for sign in range(2)] for j in range(2)]
    print("H, prefix bases, individually valid seeds by part/parity:",
          len(H), [tuple(b) for b in base], [[len(v) for v in w] for w in good], flush=True)

    def verify(chosen):
        # Independent normalization by K alone; no source-chart quotient.
        centers, odd = set(), set()
        for v,s in chosen:
            p = seeds[v]
            tr = table(p[3:]) if False else bytes.maketrans(bytes(range(9)),p[3:])
            for h in H:
                q = p[:3]+bytes(h[i] for i in s).translate(tr)
                centers.add(right_cell(q))
                qt = table(q)
                for t in swaps:
                    odd.add(right_cell(t.translate(qt)))
        assert len(centers)==2*1512 and len(odd)==len(centers)*66
        print("PACKING (part,source chart,seed):",
              [(v//N,list(s),list(seeds[v])) for v,s in chosen],
              "parity",signs[chosen[0][0]]^parity(chosen[0][1]),
              "centers",len(centers)*660,"distinct internal products",len(odd)*660,
              "distinct S16 products",len(centers)*660*120,flush=True)

    # All relative source charts modulo H on BOTH sides. For fixed
    # shadow cell H b K, the H-saturation of s H b K is H s H b K.
    # This saturation is exact for intersection against an H-invariant set.
    done = set()
    Ds = []
    for i,s in enumerate(rep):
        if i in done: continue
        ids = sorted({find[bytes(h[x] for x in s)] for h in H})
        assert not done.intersection(ids)
        done.update(ids)
        Ds.append((s,ids))
    assert len(done)==N
    print("relative double cosets (parity, number of left cosets):",
          sorted(Counter((parity(s),len(ids)) for s,ids in Ds).items()),flush=True)
    identity = bytes(range(9))
    edge_stats = Counter()
    for s,ids in Ds:
        flip = parity(s)
        # Another singleton double coset normalizes H, thus gives the
        # identical source subgroup and is already included at identity.
        if len(ids)==1 and s!=identity: continue
        spread = []
        for j in range(2):
            for tr in tables:
                spread.append(sum(1<<(j*N+find[rep[i].translate(tr)]) for i in ids))
        sm = {}
        for v,m in enumerate(masks):
            if m:
                z=0
                for c in shadows[v]: z |= spread[c]
                sm[v]=z
        for sign in range(2):
            A,B = good[0][sign],good[1][sign^flip]
            cross = {a:[b for b in B if not (masks[a]&sm[b])] for a in A}
            ne = sum(map(len,cross.values()))
            within = []
            for part in range(2):
                U,V = good[part][sign],good[part][sign^flip]
                within.append(sum(not (masks[a]&sm[b]) for a in U for b in V))
            edge_stats[(flip,len(ids),sign,ne,*within)] += 1
            if ne==0: continue
            def samepart(opts, need, selected):
                if not need: return selected
                for l,v in enumerate(opts):
                    if len(opts)-l<need: break
                    ans=samepart([w for w in opts[l+1:] if not (masks[v]&masks[w])],
                                 need-1,selected+[v])
                    if ans is not None: return ans
                return None
            def chooseA(opts, eligibleB, selected):
                need=copies-len(selected)
                if need==0:
                    bs=samepart(sorted(eligibleB),copies,[])
                    if bs is not None:
                        return [(v,identity) for v in selected]+[(v,s) for v in bs]
                    return None
                for l,a in enumerate(opts):
                    if len(opts)-l<need: break
                    bs=eligibleB.intersection(cross[a])
                    if len(bs)<copies: continue
                    ans=chooseA([w for w in opts[l+1:] if not (masks[a]&masks[w])],
                                bs,selected+[a])
                    if ans is not None: return ans
                return None
            sol=chooseA(A,set(B),[])
            if sol is not None:
                verify(sol)
                return True
    print("exhaustive per-part-chart search: NO packing; "
          "(chart parity,double-coset size,root parity,cross edges,within0 ordered edges,"
          "within1 ordered edges):multiplicity",sorted(edge_stats.items()),flush=True)
    return False

if not experiment(False):
    experiment(True)
```
