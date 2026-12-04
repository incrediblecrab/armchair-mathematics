```python
from itertools import product
from collections import Counter
from math import comb
from time import monotonic
import numpy as np

b = (2, 5, 7, 2)
N = 1 << 16
ALL = N - 1
S = (0x007f, 0x3f83)  # P+H, P+K, with P in the two low bits
assert [x.bit_count() for x in S] == [7, 9] and (S[0] ^ S[1]).bit_count() == 12
pc = np.array([x.bit_count() for x in range(N)], dtype=np.int16)
z = np.arange(N, dtype=np.int32)
U0 = np.ones(N, dtype=bool)
for s in S:
    U0 &= (pc[z & s] >= 2) & (pc[ALL ^ (z | s)] >= 2)

# A nonsymmetric lower bound: adjoin both seeds to each canonical product
# after deleting exactly those product members that conflict with a seed.
best = {}
for counts in product(*(range(d+1) for d in b)):
    a = sum(counts)
    if a not in range(2, 15, 2):
        continue
    X = sum(((1 << j)-1) << off for j, off in zip(counts, (0, 2, 7, 14)))
    inprod = (pc[z & X] >= (a+2)//2) & (pc[z & (ALL ^ X)] <= (14-a)//2)
    family = U0 & inprod
    family[list(S)] = True
    val = int(family.sum())
    if a not in best or val > best[a][0]:
        best[a] = (val, counts)
print("best pruned product + seeds, by even split size:", best, flush=True)

# For an unrestricted upper bound, shift a seeded family AND its known
# envelope U0 by the same sequence. S_ij is monotone under inclusion.
# Once the envelope is stable, continue shifting the family inside it.
U = U0.copy()
moves = []
for i in range(16):
    for j in range(i+1, 16):
        ix = z[((z >> i) & 1 == 0) & ((z >> j) & 1 == 1)]
        moves.append((ix, ix ^ ((1 << i) | (1 << j))))
while True:
    changed = False
    for ix, iy in moves:
        take = U[ix] & ~U[iy]
        if take.any():
            U[ix[take]], U[iy[take]] = False, True
            changed = True
    if not changed:
        break
assert U.sum() == U0.sum()

# Type (u,W,c): missing P bits, 12-bit middle mask, occupied Q bits.
# For fixed ranks, common zeros = 16-r-r' + common ones. The minimum
# intersection of two left-shift ideals is their maximum prefix excess
# (match both sets' elements to distinct earlier positions by Hall).
def typ(x):
    return 2-(x&3).bit_count(), (x>>2)&4095, (x>>14).bit_count()

def prefix(w, k):
    return (w & ((1<<k)-1)).bit_count()

def admissible(x, y):
    u,w,c = x
    v,t,d = y
    D = max(prefix(w,k)+prefix(t,k)-k for k in range(13))
    return D >= max(u+v, c+d+w.bit_count()+t.bit_count()-12)

weights = Counter(typ(int(x)) for x in z[U])
V = [v for v in sorted(weights) if admissible(v,v)]
n = len(V)
full = (1<<n)-1
def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def rows(V):
    u,w,c = np.array(V, dtype=np.int32).T
    # bits for prefix count minus P omissions >= l, and suffix count
    # plus Q occupancy <= h, on the second member of a pair.
    pre = np.array([pc[w & ((1<<k)-1)] for k in range(13)])
    sfx = pc[w] + c - pre
    lo = [{l:pack(pre[k]-u >= l) for l in range(-14,17)} for k in range(13)]
    hi = [{h:pack(sfx[k] <= h) for h in range(-16,29)} for k in range(13)]
    out = []
    for a,m,d in V:
        bitset = 0
        for k in range(13):
            p = prefix(m,k)
            bitset |= lo[k][a+k-p] & hi[k][12-k+p-d-m.bit_count()]
        out.append(bitset)
    return out

R = rows(V)
order = sorted(range(n), key=lambda j: (-R[j].bit_count(), -weights[V[j]], V[j]))
V = [V[j] for j in order]
R = rows(V)
ids = {v:i for i,v in enumerate(V)}
bad = [full ^ r for r in R]
wt = [weights[v] for v in V]
for j in range(0,n,max(1,n//73)):
    assert all(((R[j]>>i)&1) == admissible(V[j],V[i]) for i in range(0,n,max(1,n//97)))
print("shifted seed envelope size / eligible types / eligible weight:",
      int(U.sum()), n, sum(wt), flush=True)

# Every outsider of rank r forces a single literal gate: the earliest
# possible set of rank r with too few bits before the split. Earlier
# means larger in every prefix. A shifted family must contain its gate.
gates = {}
for split in range(7):
    a = 2+2*split
    dic = {}
    out = {}
    for j,(u,w,c) in enumerate(V):
        r = 2-u+w.bit_count()+c
        T = max(2+split, r-(6-split))
        if 2-u+prefix(w,2*split) < T:
            out[r] = out.get(r,0) | 1<<j
    for r,A in out.items():
        T = max(2+split, r-(6-split))
        p = min(a,r,T-1)
        assert p >= 0 and r-p <= 16-a
        g = ((1<<p)-1) | (((1<<(r-p))-1)<<a)
        gj = ids.get(typ(g),-1) if U[g] else -1
        dic[r] = (A, gj)
    gates[split] = dic

def children(A, split):
    ds = [(r, mask & A, g) for r,(mask,g) in gates[split].items() if mask & A]
    # Restrictive gates first; remove earlier outsider ranks on later branches.
    ds.sort(key=lambda t: ((A & R[t[2]]).bit_count() if t[2]>=0 else -1,t[0]))
    ans = []
    for r,m,g in ds:
        if g >= 0 and (A>>g)&1:
            ans.append((r,A & R[g]))
        A &= ~m
    # The unreturned last branch lies in this split's canonical product.
    return ans

M = 8649
def cover(A):
    left = wt.copy()
    cost = 0
    while A:
        C = []
        avail = A
        while avail:
            bit = avail & -avail
            j = bit.bit_length()-1
            C.append((j,bit))
            avail &= bad[j]
        pay = min(left[j] for j,_ in C)
        cost += pay
        for j,bit in C:
            left[j] -= pay
            if left[j] == 0:
                A ^= bit
    return cost

root = children(full,3)
first = [(r, cover(A), A) for r,A in root]
print("first outsider rank / exact integer clique-cover upper bound:",
      [(r,c) for r,c,_ in first], flush=True)

# On open leaves try another product. A leaf closes if every possible
# first-outsider branch closes. Nothing here assumes the original family
# is a union of cells. Stop well inside the sandbox limit.
start = monotonic()
stats = Counter()
open_leaves = []
def search(A, used, path, budget):
    if monotonic()-start > 130:
        open_leaves.append((path,budget,"time"))
        return
    if len(used) == 7:
        open_leaves.append((path,budget,"all splits"))
        return
    choices = []
    for s in range(7):
        if s in used:
            continue
        ch = children(A,s)
        key = (max((B.bit_count() for _,B in ch), default=0),
               sum(B.bit_count()**2 for _,B in ch),abs(s-3),s)
        choices.append((key,s,ch))
    _,s,ch = min(choices)
    stats["split nodes"] += 1
    for r,B in ch:
        if monotonic()-start > 130:
            open_leaves.append((path+((s,r),),budget,"time"))
            continue
        c = cover(B)
        stats["covers"] += 1
        if c > M:
            search(B,used|{s},path+((s,r),),min(c,budget))
        else:
            stats["closed by cover"] += 1

for r,c,A in sorted(first,key=lambda t:t[1],reverse=True):
    if c > M:
        search(A,{3},((3,r),),c)
print("secondary branching:", dict(stats), "unclosed leaves:", len(open_leaves))
print("largest remaining inherited bounds:", sorted(open_leaves,key=lambda t:-t[1])[:8])
```
