```python
import numpy as np
from itertools import combinations
from collections import Counter

Q = (0, 2, 4, 6, 7, 32, 33, 35, 37, 39)
L = np.array([0, 6, 0, 6, 0, 6, 0, 0])
U = np.array([7, 7, 1, 7, 1, 7, 1, 7])
v = np.arange(8)
links = [v[None, :] >= L[:, None],
         v[None, :] > v[:, None],
         v[None, :] > v[:, None],
         v[:, None] <= U[None, :]]
reach = np.eye(8, dtype=bool)
for link in links:
    reach = reach @ link
B = np.zeros((40, 40), dtype=bool)
for i, j in combinations(range(5), 2):
    A = links[i] if j == i+1 else ~reach if (i, j) == (0, 4) else np.ones((8, 8), bool)
    B[8*i:8*i+8, 8*j:8*j+8] = A
    B[8*j:8*j+8, 8*i:8*i+8] = A.T

def cert(A):
    D = np.triu(A.astype(np.int64), 1)
    red = np.triu(~A, 1)
    I = R = red.astype(np.int64)
    for _ in range(8):
        I, R = (red * (R[::-1].cumsum(axis=0)[::-1] - R),
                red * (I.cumsum(axis=1) - I))
    return int(I.sum()), int(R.sum()), int(((D@D@D@D)*D).sum())

assert cert(B) == (1, 1, 0)
n = 39
h = np.arange(n)
upper = np.triu(np.ones((n,n), dtype=bool), 1)
drop = np.array([np.delete(h, i) for i in h])

def pack(A):
    return np.packbits(A).tobytes()

banned = set()
for i, j in combinations(range(40), 2):
    if i in Q or j in Q:
        w = [t for t in range(40) if t not in (i, j)]
        A = B[np.ix_(w,w)]
        banned.update((pack(A), pack(A[::-1,::-1])))

def banned_subcore(A):
    sub = A[drop[:,:,None], drop[:,None,:]].reshape(n, -1)
    return any(s.tobytes() in banned for s in np.packbits(sub, axis=1))

def redfree_cuts(As):
    # For arc i..j, f starts i,j,... and g starts j,i,... .
    # col accumulates max g(k,j); row accumulates max f(i,k).
    row = np.ones((len(As),n), np.uint8)
    col = row.copy()
    bad = np.zeros_like(row, dtype=bool)
    for d in range(1,n):
        col = np.roll(col, -1, axis=1)
        red = ~As[:,h,(h+d)%n]
        f, g = (col+1)*red, (row+1)*red
        row, col = np.maximum(row,f), np.maximum(col,g)
        bad |= np.roll(bad,-1,axis=1) | (f>=10) | (g>=10)
    return ~bad

# Cut the original circle into A=[i,j), B'=[j,k), C=[k,i).
# Every nonrotation exchange has circular order A,C,B'. A linear cut
# is reachable iff it lies in/on an unchanged segment whose other two
# segments both have length >=3. Exchanging the whole circle is a rotation.
triples, perms, legal = [], [], []
for i,j,k in combinations(range(n),3):
    segs = [h[i:j], np.r_[h[k:],h[:i]], h[j:k]]
    lens = list(map(len,segs))
    if sum(t>=3 for t in lens)<2:
        continue
    allowed = np.zeros(n, bool)
    start = 0
    for s,t in enumerate(lens):
        if all(lens[r]>=3 for r in range(3) if r!=s):
            allowed[(start+np.arange(t+1))%n] = True
        start += t
    triples.append((i,j,k))
    perms.append(np.concatenate(segs))
    legal.append(allowed)
perms, legal = np.array(perms), np.array(legal)

# Verify the circular red DP in both positive and negative cases against
# the independent integer copy counter used for the seed certificate.
w = np.delete(np.arange(40), Q[0])
for order in [w, w[perms[len(perms)//3]]]:
    A = B[np.ix_(order,order)]
    ok = redfree_cuts(A[None])[0]
    for s in range(n):
        idx = (h+s)%n
        assert ok[s] == (cert(A[np.ix_(idx,idx)])[:2] == (0,0))

reps, old = {}, set()
total = Counter()
for q in Q:
    w = np.delete(np.arange(40), q)
    stat = Counter()
    for lo in range(0,len(triples),128):
        order = w[perms[lo:lo+128]]
        As = B[order[:,:,None],order[:,None,:]]
        D = (As & upper).astype(np.uint8)
        D2 = ((D@D)!=0).astype(np.uint8)
        # Both products count at most 39 possible intermediate vertices.
        blueok = ~np.any(((D2@D2)!=0) & D.astype(bool), axis=(1,2))
        good = np.flatnonzero(blueok)
        stat["circular"] += len(As)
        stat["bluefree"] += len(good)
        stat["linear"] += int(legal[lo:lo+len(As)].sum())
        if not len(good):
            continue
        masks = redfree_cuts(As[good]) & legal[lo+good]
        for r,s in zip(*np.nonzero(masks)):
            t = good[r]
            stat["bothfree"] += 1
            idx = (h+s)%n
            A = As[t][np.ix_(idx,idx)]
            key = min(pack(A),pack(A[::-1,::-1]))
            if key in old:
                stat["old38"] += 1
            elif key in reps:
                stat["new_raw"] += 1
            elif banned_subcore(A):
                old.add(key)
                stat["old38"] += 1
            else:
                i,j,k = triples[lo+t]
                reps[key] = (q,i,j,k,int(s))
                stat["new_raw"] += 1
                stat["first_seen"] += 1
    total.update(stat)
    print("q",q,dict(stat),flush=True)

print("TOTAL",dict(total),"distinct containing excluded 38-core",len(old),
      "distinct new up to reflection",len(reps))
print("Representatives (q,i,j,k,s), left-rotate A,C,B' by s:",
      list(reps.values())[:40])
if 40 < len(reps) <= 12000:
    import base64, zlib
    data = bytes(x for rep in reps.values() for x in rep)
    print("All representatives as zlib+base85, five bytes each:",
          base64.b85encode(zlib.compress(data,9)).decode())
```
