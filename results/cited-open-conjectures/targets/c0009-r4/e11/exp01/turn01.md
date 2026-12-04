```python
from collections import Counter
from itertools import combinations
from tempfile import NamedTemporaryFile
from time import monotonic
import numpy as np

start = monotonic()

# In anchor order, a blue core edge must strictly increase the level.
# Test the forced-red graph in the LINEAR order specified by the cut.
def core_ok(w, c):
    n = len(w)
    v = w[c:] + w[:c]
    split = n - c
    col = [1] * n
    for i in range(n - 2, -1, -1):
        row = 1
        for j in range(i + 1, n):
            red = v[i] <= v[j] if i < split <= j else v[i] >= v[j]
            if red:
                # low->high can continue high->low in the same column;
                # high->low can continue low->high in the same row.
                low, high = 1 + col[j], 1 + row
                if max(low, high) >= 10:
                    return False
                row = max(row, low)
                col[j] = max(col[j], high)
    return True

# Every two full levels need a blue perfect matching: otherwise a vertex
# cover of size <=8 leaves a red K10. Hence each projected word is Dyck.
pairs = []
ndyck = 0
for ones in combinations(range(18), 9):
    if any(t < 2*i+1 for i,t in enumerate(ones)):
        continue
    ndyck += 1
    w = bytearray(18)
    for i in ones:
        w[i] = 1
    w = bytes(w)
    for c in range(19):
        if core_ok(w, c):
            pairs.append(w[:c] + b'\x03' + w[c:])
print("two levels: Dyck words, surviving marked words:", ndyck, len(pairs), flush=True)

# Join all three projections, including their projected linear cut (symbol 3).
trie = [{}]
for s in pairs:
    u = 0
    for a in s:
        if a not in trie[u]:
            trie[u][a] = len(trie)
            trie.append({})
        u = trie[u][a]

core = []
njoin = 0
def join(s, a, b, d):
    global njoin
    if len(s) == 28:
        njoin += 1
        c = s.index(3)
        w = s[:c] + s[c+1:]
        if core_ok(w, c):
            core.append((w,c))
        return
    A, B, D = trie[a], trie[b], trie[d]  # projections 01, 02, 12
    if 0 in A and 0 in B:
        join(s+b'\0', A[0], B[0], d)
    if 1 in A and 0 in D:
        join(s+b'\1', A[1], b, D[0])
    if 1 in B and 1 in D:
        join(s+b'\2', a, B[1], D[1])
    if 3 in A and 3 in B and 3 in D:
        join(s+b'\3', A[3], B[3], D[3])
join(b'', 0, 0, 0)
print("three pair projections compatible:", njoin, "full forced-core survivors:", len(core),
      "elapsed", round(monotonic()-start,1), flush=True)

# p=0..28 inserts x before the p-th vertex of the LINEAR 28-core, or
# after all 28. In particular p=0 and p=28 are distinct cuts in one gap.
# Type t=2*p+s, s=0 for earlier-only, 1 for later-only blue neighbors.
P = np.array([[(c+1+i)%28 for i in range(28)] for c in range(28)], dtype=np.int8)
W = np.array([list(w) for w,c in core], dtype=np.int8).reshape(-1,27)
C = np.array([c for w,c in core], dtype=np.int8)
opts = np.zeros(len(core), dtype=np.uint64)
cross = np.arange(1,28, dtype=np.int8)
tested = 0

def screen(ii, slots):
    global tested
    n = len(ii)
    if not n:
        return
    tested += n
    p, side = slots//2, slots%2
    g = (C[ii]+p)%28
    # IDs: 0=z, 1..27=neighbors, 28=outsider. M is the *minimum*
    # red graph for this slot; all optional edges are initially blue.
    lev = W[ii]
    M = np.zeros((n,29,29), dtype=bool)
    upper = np.triu(lev[:,:,None] >= lev[:,None,:],1)
    M[:,1:28,1:28] = upper | upper.transpose(0,2,1)
    rx = (cross[None,:] > g[:,None]) ^ side[:,None].astype(bool)
    M[:,28,1:28] = M[:,1:28,28] = rx
    M[:,0,28] = M[:,28,0] = True
    for h in range(3):
        assert np.all(((~rx) & (lev==h)).any(axis=1))
    u = np.arange(29)[None,:]
    seq = P[C[ii,None], np.clip(u-(u>p[:,None]),0,27)]
    seq[u==p[:,None]] = 28
    ix = np.arange(n)[:,None,None]
    red = np.ascontiguousarray(M[ix,seq[:,:,None],seq[:,None,:]].transpose(1,2,0))
    col = np.ones((29,n), dtype=np.uint8)
    ok = np.ones(n, dtype=bool)
    for i in range(27,-1,-1):
        row = np.ones(n, dtype=np.uint8)
        for j in range(i+1,29):
            e = red[i,j]
            low, high = (col[j]+1)*e, (row+1)*e
            ok &= (low<10) & (high<10)
            np.maximum(row,low,out=row)
            np.maximum(col[j],high,out=col[j])
    np.bitwise_or.at(opts,ii[ok],np.left_shift(np.uint64(1),slots[ok].astype(np.uint64)))

# Cheap necessary test before the interval DP: x must see all three levels
# on its chosen side. Work in bounded batches.
for lo in range(0,len(core),64):
    ii = np.arange(lo,min(lo+64,len(core)))
    pos = np.arange(58)[None,:]
    gaps = (C[ii,None]+pos//2)%28
    valid = np.ones(gaps.shape,dtype=bool)
    for h in range(3):
        first = (W[ii]==h).argmax(axis=1)[:,None]+1
        last = 27-(W[ii,::-1]==h).argmax(axis=1)[:,None]
        valid &= np.where(pos%2==0, gaps>=first, gaps<last)
    i,t = np.nonzero(valid)
    screen(ii[i],t)

f = NamedTemporaryFile(prefix="d27_gap_side_", suffix=".npz", dir=".", delete=False)
with f:
    np.savez_compressed(f,W=W,C=C,opts=opts)
hist = Counter(int(x).bit_count() for x in opts)
print("word-cut/one-outsider types tested:",tested, "survived:",sum(k*v for k,v in hist.items()))
print("histogram #viable types -> #word-cuts:",sorted(hist.items()))
print("word-cuts exhausted before joint search:",hist[0], "timeouts: 0")
print("stored W,C,opts:",f.name, "elapsed",round(monotonic()-start,1))
```
