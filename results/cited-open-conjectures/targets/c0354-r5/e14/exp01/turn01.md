```python
from math import comb
from time import monotonic
from functools import lru_cache
import base64, struct, zlib
import numpy as np

start = monotonic()
F = 65535
pc = int.bit_count
ranks = range(2, 15)
target = 8650

def factor(k):
    if k < 2:
        return 0
    d = k - (k % 2)
    return (1 << (k % 2)) * sum(comb(d, j) for j in range((d-2)//2 + 1))

print("Katona product sizes, first block 2 through 14:",
      [factor(k)*factor(16-k) for k in ranks], flush=True)

# head[s][j] consists of the first j elements of s; bit 0 is element 1.
head = [()] * 65536
head[0] = (0,)
for s in range(1, 65536):
    head[s] = head[s ^ (1 << (s.bit_length()-1))] + (s,)

def gate_conflict(s, t):
    m = max(2, pc(s) + t - 14)
    return head[(F ^ s) | head[s][m-1]][t]

def precedes(a, b):
    # Same rank. Can a be obtained from b by adjacent left shifts?
    while a:
        if (a & -a) > (b & -b):
            return False
        a &= a-1
        b &= b-1
    return True

levels = [[] for _ in range(17)]
for s in range(65536):
    r = pc(s)
    if 2 <= r <= 14 and not precedes(gate_conflict(s, r), s):
        levels[r].append(s)

# up[s] lists surviving variables at this rank whose inclusion forces x_s.
# The recurrence uses exactly the adjacent-shift implications, including
# intermediate masks which are themselves ineligible.
up = [0] * 65536
flat = []
offset = [0] * 17
for r in ranks:
    offset[r] = len(flat)
    flat.extend(levels[r])
    for j, s in enumerate(levels[r]):
        up[s] = 1 << j
for s in range(F, -1, -1):
    if 2 <= pc(s) <= 14:
        moves = s & ~(s >> 1) & 32767
        while moves:
            d = moves & -moves
            up[s] |= up[s+d]
            moves -= d

# Propagate x_s + x_G <= 1 through those implications. Order the variables
# by increasing conflict degree to obtain deterministic integer clique covers.
def parts(s):
    return [up[gate_conflict(s, t)] for t in ranks]

degrees = [sum(map(pc, parts(s))) for s in flat]
perm = np.asarray(sorted(range(len(flat)), key=lambda j: (degrees[j], flat[j])),
                  dtype=np.intp)
order = [flat[int(j)] for j in perm]
N = len(order)
ALL = (1 << N) - 1
width = (N+7)//8
idx = {s:i for i,s in enumerate(order)}

def reorder(b):
    a = np.frombuffer(b.to_bytes(width, "little"), dtype=np.uint8)
    return int.from_bytes(np.packbits(np.unpackbits(a, bitorder="little")[perm],
                                     bitorder="little").tobytes(), "little")

conf = []
for i,s in enumerate(order):
    row = reorder(sum(b << offset[t] for t,b in zip(ranks, parts(s))))
    assert not (row >> i) & 1 and pc(row) == degrees[int(perm[i])]
    conf.append(row)

@lru_cache(None)
def above(s):
    return reorder(up[s] << offset[pc(s)])

# Independent verification of every conflict row. The rank-t gate precedes T
# iff every prefix k satisfies |T intersect [k]| <= k-|s intersect [k]|+m-1.
# Its negation for m=max(2,r+t-14) requires both a prefix intersection
# witness and a suffix common-omission witness (not necessarily at the same k).
def threshold_rows(suffix):
    tbl = []
    for k in range(17):
        b = (1 << k)-1
        vals = [pc((F ^ s) & (F ^ b)) if suffix else pc(s & b) for s in order]
        exact = [0]*19
        for i,v in enumerate(vals):
            exact[v] |= 1 << i
        for j in range(17,-1,-1):
            exact[j] |= exact[j+1]
        tbl.append(exact)
    return tbl

pr, su = threshold_rows(False), threshold_rows(True)
for i,s in enumerate(order):
    yes1 = yes2 = 0
    for k in range(17):
        h = pc(s & ((1 << k)-1))
        yes1 |= pr[k][k-h+2]
        yes2 |= su[k][pc(s)-h+2]
    assert conf[i] == (ALL ^ (yes1 & yes2))
print("audited conflict rows:", N, "unordered conflict edges:", sum(degrees)//2,
      "eligible by rank:", list(map(len, levels[2:15])), flush=True)

def product(s):
    return pc(s & 255) >= 5 and pc(s >> 8) <= 3

P = sum(1 << i for i,s in enumerate(order) if product(s))
assert pc(P) == 8649
assert all(not (conf[i] & P) for i,s in enumerate(order) if product(s))

def cover(U):
    # Partition U into conflict cliques. The inner candidates conflict with
    # every member already charged to this clique. Thus each clique costs 1.
    left = U
    cost = 0
    while left:
        candidates = left
        cost += 1
        while candidates:
            b = candidates & -candidates
            left ^= b
            candidates &= conf[b.bit_length()-1]
    return cost

rank_order = (2,14,3,13,4,12,5,11,6,10,7,9,8)
roots, trees, queues = {}, {}, {}
U = ALL
print("first outsider rank : eligible after forcing gate, clique upper bound",
      flush=True)
for r in rank_order:
    a = min(8, r, max(4,r-4))
    g = ((1 << a)-1) | (((1 << (r-a))-1) << 8)
    outside = sum(1 << i for i,s in enumerate(order) if pc(s)==r and not product(s))
    assert above(g) == outside
    branch = U & ~conf[idx[g]]
    ub = cover(branch)
    roots[r] = branch
    trees[r] = {1:0} if ub < target else {}
    queues[r] = [] if ub < target else [(1,branch,ub)]
    print(r, pc(branch), ub, flush=True)
    U &= ~outside
assert U == P

# Additional Boolean branches if a rank cover does not suffice.
# Include v: remove all conflicts. Exclude v: remove its entire right cone.
# Try threshold gates first, then fall back to any nonisolated variable.
simple = set()
for k in range(1,16):
    for r in ranks:
        for a in range(max(0,r+k-16),min(r,k)+1):
            g = ((1 << a)-1) | (((1 << (r-a))-1) << k)
            if g in idx:
                simple.add(idx[g])
simple = [(i,1 << i,above(order[i])) for i in sorted(simple)]

def pivot(U):
    best, winner = -1, None
    for i,bit,cone in simple:
        if not (U & bit):
            continue
        x = pc(U & conf[i])
        if not x:
            continue
        y = pc(U & cone)
        score = (1024*x*y)//(x+y)
        if score > best:
            best, winner = score,i
    if winner is None:
        c = U
        while c:
            b = c & -c
            i = b.bit_length()-1
            if U & conf[i]:
                return i
            c -= b
    return winner

def export(U):
    fam = sorted(s for i,s in enumerate(order) if (U >> i) & 1)
    member = set(fam)
    for s in fam:
        left = (s >> 1) & ~s
        while left:
            d = left & -left
            assert s-d in member
            left -= d
    arr = np.asarray(fam, dtype=np.uint16)
    lut = np.fromiter((pc(i) for i in range(65536)), dtype=np.uint8)
    mi, ma = 16,0
    for j,s in enumerate(arr):
        mi = min(mi, int(lut[arr[j:] & s].min()))
        ma = max(ma, int(lut[arr[j:] | s].max()))
    assert len(fam) >= target and mi >= 2 and ma <= 14
    raw = sum(1 << s for s in fam).to_bytes(8192,"little")
    print("WITNESS: size,min_intersection,max_union",len(fam),mi,ma,
          "base85(zlib(little-endian membership bits indexed by literal mask)):",
          base64.b85encode(zlib.compress(raw,9)).decode(), flush=True)

def packtree(tree):
    out = []
    def visit(path):
        v = tree[path]
        out.append(v)
        if v:
            visit(2*path)
            visit(2*path+1)
    visit(1)
    return base64.b85encode(zlib.compress(struct.pack("<%dH"%len(out),*out),9)).decode()

nodes = 0
found = False
while not found and any(queues.values()) and monotonic()-start < 267:
    for r in rank_order:
        if not queues[r]:
            continue
        path,B,ub = queues[r].pop()
        nodes += 1
        if ub is None:
            ub = pc(B) if pc(B)<target else cover(B)
        if ub < target:
            trees[r][path] = 0
            continue
        i = pivot(B)
        if i is None:
            export(B)
            found = True
            break
        s = order[i]
        trees[r][path] = s
        children = [(2*path,B & ~conf[i],None),
                    (2*path+1,B & ~above(s),None)]
        queues[r].extend(sorted(children,key=lambda item:-pc(item[1])))
print("additional nodes",nodes,"elapsed",round(monotonic()-start,2),flush=True)
for r in rank_order:
    if queues[r]:
        print("OPEN",r,"pending subtrees",len(queues[r]),"processed",len(trees[r]))
    else:
        print("CLOSED",r,"preorder u16le (0=cover leaf; literal pivot: include,exclude)",
              packtree(trees[r]))
print("status:", "WITNESS" if found else "OPEN" if any(queues.values())
      else "INTEGER PROOF: all outsider ranks closed; no-outsider bound 8649")
```
