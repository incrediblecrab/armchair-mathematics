```python
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
import random

def tab(p):
    return bytes.maketrans(bytes(range(len(p))), bytes(p))

def closure(n, gens, cap=None):
    e = bytes(range(n))
    seq, seen = [e], {e}
    gs = list(map(tab, gens))
    for p in seq:
        for g in gs:
            q = p.translate(g)
            if q not in seen:
                seq.append(q)
                seen.add(q)
                if cap is not None and len(seq) > cap:
                    return []
    return seq

def parity(p):
    return sum(a > b for a,b in combinations(p,2)) & 1

def mul(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v

H = closure(9, [
    [x ^ 1 for x in range(8)] + [8],
    [mul(2,x) for x in range(8)] + [8],
    [8] + [next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)] + [0]
])
assert len(H)==504 and not any(map(parity,H))
rank, reps = {}, []
for tail in permutations(range(3,9)):
    p = bytes((0,1,2)+tail)
    k = len(reps)
    reps.append(p)
    tr = tab(p)
    for h in H:
        rank[h.translate(tr)] = k
assert len(rank)==362880 and len(reps)==720

# All relative charts: type(x) indexes H x H. Each double coset is
# stored as a list of left cosets. A third chart needs only S9/H.
ht = list(map(tab,H))
rt = list(map(tab,reps))
ds, drep, dtype = [], [], {}
for i,s in enumerate(reps):
    if i in dtype:
        continue
    ids = sorted({rank[s.translate(t)] for t in ht})
    for j in ids:
        assert j not in dtype
        dtype[j] = len(ds)
    ds.append(ids)
    drep.append(s)
def inverse(s):
    return bytes(s.index(i) for i in range(len(s)))
right = list(map(inverse,reps))
dflip = list(map(parity,drep))
third = []
for s in drep:
    si = inverse(s)
    third.append(sorted({(dtype[rank[t]], dtype[rank[si.translate(tab(t))]]) for t in right}))
# mulrank[r][b] = H r b, for normalized nine-letter representatives.
mulrank = [[rank[r.translate(t)] for t in rt] for r in reps]
assert len(dtype)==720 and len(ds)==13

J = bytes(range(11))
a = J[1:]+J[:1]
b = bytearray(J)
for cyc in ((2,6,10,7),(3,9,4,5)):
    for i,x in enumerate(cyc):
        b[x] = cyc[(i+1)%4]
M = closure(11,[a,b])
assert len(M)==7920
for s in M:
    if s!=J and s.translate(tab(s))==J:
        L = closure(11,[a,s],660)
        if len(L)==660:
            break
assert len(L)==660
cos, cr = {}, []
for p in M:
    if p not in cos:
        j = len(cr)
        cr.append(p)
        pt = tab(p)
        for l in L:
            cos[l.translate(pt)] = j
assert len(cr)==12
G = [bytes(cos[r.translate(tab(p))] for r in cr) for p in M]
F = [p+bytes([11]) for p in M]
I = bytes(range(12))
prefix = [bytes(u) for u in permutations(I,3)]
rem = {u:bytes(x for x in I if x not in u) for u in prefix}
red = {u:bytes.maketrans(rem[u],bytes(range(9))) for u in prefix}
T = []
for i,j in combinations(I,2):
    t = bytearray(I)
    t[i],t[j] = t[j],t[i]
    T.append(bytes(t))

record = 780*1512
def run(name,K,budget=8):
    global record
    assert not any(map(parity,K))
    kt = list(map(tab,K))
    norm, bases, sts, osize = {}, [], [], []
    for u in prefix:
        if u in norm:
            continue
        j = len(bases)
        bases.append(u)
        st = []
        for k in kt:
            v = u.translate(k)
            rr = rem[u].translate(k)
            norm.setdefault(v,(j,bytes.maketrans(rr,bytes(range(9)))))
            if v==u:
                st.append(tab(rr.translate(red[u])))
        sts.append(st)
        osize.append(len(K)//len(st))
    assert sum(osize)==1320
    weight, cellrep, cmap, opts = [], [], [], []
    for j,u in enumerate(bases):
        row = [-1]*720
        cmap.append(row)
        lift = bytes.maketrans(bytes(range(9)),rem[u])
        us = []
        for i,r in enumerate(reps):
            if row[i]>=0:
                continue
            ids = {rank[r.translate(s)] for s in sts[j]}
            c = len(weight)
            weight.append(len(ids)*osize[j])
            cellrep.append((j,i))
            for z in ids:
                assert row[z]==-1
                row[z] = c
            if len(ids)<=3:
                us.append((u+r.translate(lift),len(ids)))
        opts.append(us)

    def cell(q):
        j,tr = norm[q[:3]]
        return cmap[j][rank[q[3:].translate(tr)]]

    masks, shadows, seed, sizes, signs, partof, parts = [], [], [], [], [], [], []
    for j,us in enumerate(opts):
        part = []
        for p,m in us:
            tr = tab(p)
            hits = sorted({cell(t.translate(tr)) for t in T})
            # These cells are the entire T H p K. Compare the number of
            # products with 66 times the actual orbit size, not seed count.
            if sum(weight[i] for i in hits)!=66*osize[j]*m:
                continue
            part.append(len(seed))
            seed.append(p)
            sizes.append(m)
            signs.append(parity(p))
            partof.append(j)
            shadows.append(hits)
            masks.append(sum(1<<i for i in hits))
        parts.append(part)
    print(name,"|K|",len(K),"prefix orbit sizes",osize,
          "self-compatible orbit counts by fiber mass",
          sorted(Counter(sizes).items()),flush=True)

    @lru_cache(maxsize=24000)
    def spread_cell(d,c):
        j,b = cellrep[c]
        return sum(1<<v for v in {cmap[j][mulrank[i][b]] for i in ds[d]})
    @lru_cache(maxsize=4000)
    def spread(d,v):
        if d==0:
            return masks[v]
        m = 0
        for c in shadows[v]:
            m |= spread_cell(d,c)
        return m
    def compatible(v,w,d):
        return signs[v]==(signs[w]^dflip[d]) and not (masks[v]&spread(d,w))

    # A local triple with *independent* charts for all its K-orbits.
    # Normalize the first chart to identity. For two remaining charts s,t
    # only type(s), type(t), type(s^-1 t) affect pairwise compatibility.
    # A common odd source change converts any all-odd solution to all-even.
    def localmax(U):
        if not U:
            return 0
        if any(sizes[v]==3 for v in U):
            return 3
        singles = [v for v in U if sizes[v]==1]
        doubles = [v for v in U if sizes[v]==2]
        nd = range(len(ds))
        for v in doubles:
            for d in nd:
                if any(compatible(v,w,d) for w in singles):
                    return 3
        best = 2 if doubles else 1
        for v in singles:
            near = [[w for w in singles if compatible(v,w,d)] for d in nd]
            for d,ws in enumerate(near):
                if not ws:
                    continue
                best = 2
                for d0,d1 in third[d]:
                    if near[d0] and any(compatible(w,z,d1) for w in ws for z in near[d0]):
                        return 3
        return best

    # An identity-chart local configuration already proves localmax==3.
    def configs(U,occupied,need=3):
        vs = [v for v in U if not masks[v]&occupied]
        def rec(start,left,mask,sel):
            if not left:
                yield sel,mask
                return
            for i in range(start,len(vs)):
                v = vs[i]
                if sizes[v]<=left and not masks[v]&mask:
                    yield from rec(i+1,left-sizes[v],mask|masks[v],sel+(v,))
        yield from rec(0,need,0,())

    psign = [[[v for v in U if signs[v]==s] for U in parts] for s in range(2)]
    common = [[next(configs(U,0),None) is not None for U in ps] for ps in psign]
    loc = [3 if common[0][j] or common[1][j] else localmax(U) for j,U in enumerate(parts)]
    print(" exact local maxima allowing independent source charts:",loc,
          "weighted upper bound on 504-center subpackets:",sum(m*z for m,z in zip(loc,osize)),
          "of 3960 required",flush=True)

    # Common-chart search still allows one, two or three cosets in a
    # target-stabilizer orbit. Retain the best partial pack as well.
    best, bw = [], 0
    def save(sel):
        nonlocal best,bw
        z = sum(sizes[v]*osize[partof[v]] for v in sel)
        if z>bw:
            best,bw = sel[:],z
    rng = random.Random(168504)
    for sign,ps in enumerate(psign):
        pool = sum(ps,[])
        for rep in range(36):
            order = pool[:]
            rng.shuffle(order)
            if rep%3:
                order.sort(key=lambda v:-sizes[v]*osize[partof[v]])
            occupied,sel,mass = 0,[],[0]*len(parts)
            for v in order:
                j = partof[v]
                if sizes[v]+mass[j]<=3 and not masks[v]&occupied:
                    sel.append(v)
                    mass[j] += sizes[v]
                    occupied |= masks[v]
            save(sel)
        if bw==3960:
            break
        if not all(common[sign]):
            print(" common chart parity",sign,"impossible in a single prefix orbit",flush=True)
            continue
        nodes = 0
        deadline = monotonic()+budget
        def dfs(left,occupied,sel):
            nonlocal nodes
            nodes += 1
            if monotonic()>deadline:
                raise TimeoutError
            if not left:
                save(sel)
                return True
            j = min(left,key=lambda j:sum(not masks[v]&occupied for v in ps[j]))
            rest = [k for k in left if k!=j]
            for vs,m in configs(ps[j],occupied):
                if dfs(rest,occupied|m,sel+list(vs)):
                    return True
            return False
        try:
            outcome = "YES" if dfs(list(range(len(parts))),0,[]) else "exhaustive NO"
        except TimeoutError:
            outcome = "incomplete"
        print(" common chart parity",sign,outcome,"nodes",nodes,flush=True)
        if bw==3960:
            break
    print(" best common-chart subpacket count",bw,flush=True)
    if bw*504>record:
        # Expand K and quotient only by H. If the selected sign is odd,
        # prepend a fixed swap of two marker inputs to every center.
        sign = signs[best[0]]
        packets = {}
        def hcell(p):
            return p[:3],rank[p[3:].translate(red[p[:3]])]
        for v in best:
            for k in kt:
                p = seed[v].translate(k)
                if sign:
                    p = p[1:2]+p[:1]+p[2:]
                assert not parity(p)
                packets[hcell(p)] = p
        assert len(packets)==bw and max(Counter(u for u,r in packets).values())<=3
        odd = set()
        for p in packets.values():
            tr = tab(p)
            for t in T:
                odd.add(hcell(t.translate(tr)))
        assert len(odd)==66*bw
        record = bw*504
        print(" VERIFIED",name,"seeds",["".join(format(x,"x") for x in seed[v]) for v in best],
              "prepend marker swap",bool(sign),"centers",record,"internal products",len(odd)*504,
              "S16 products",record*120,flush=True)
    spread.cache_clear()
    spread_cell.cache_clear()
    return bw==3960

tr = bytes([(x+1)%11 for x in range(11)]+[11])
sc = bytes([3*x%11 for x in range(11)]+[11])
cases = [
    ("transitive M11",G),("M11 fixing infinity",F),
    ("transitive-model M10",[q for p,q in zip(M,G) if p[0]==0]),
    ("fixed-infinity M10",[q for q in F if q[0]==0]),
    ("12-point unordered pair",[q for q in G if {q[0],q[1]}=={0,1}]),
    ("11-point unordered pair",[q for p,q in zip(M,G) if {p[0],p[1]}=={0,1}]),
    ("12-point ordered pair",[q for q in G if q[:2]==bytes((0,1))]),
    ("11-point ordered pair",[q for p,q in zip(M,G) if p[:2]==bytes((0,1))]),
    ("PSL2(11)",closure(12,[tr,[11]+[-pow(x,-1,11)%11 for x in range(1,11)]+[0]])),
    ("affine on eleven fixing infinity",closure(12,[tr,sc]))
]
for name,K in cases:
    if run(name,K):
        break
```
