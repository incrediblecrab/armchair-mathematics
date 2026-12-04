```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

V = tuple(combinations(range(1, 8), 3))
n0 = len(V)
F = (1 << n0) - 1
def bits(it):
    return sum(1 << i for i in it)
def ids(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b
M = [bits(t) for t in V]
D = [bits(j for j in range(n0) if not (x & M[j])) for x in M]
def union(rows, s):
    u = 0
    for i in ids(s):
        u |= rows[i]
    return u

# Check the minimum-opposite-degree obstruction on every oriented base P4.
# An opposite base edge outside U=N_base[P4] switches with the alternating
# P4 to an induced P6. Thus each retained vertex outside U would need
# three base neighbours inside U if the minimum opposite degree were three.
def is_path6(rows):
    if sorted(x.bit_count() for x in rows) != [1,1,2,2,2,2]:
        return False
    s = 1
    while True:
        t = s | union(rows, s)
        if t == s:
            return s == 63
        s = t

for shores in ((a,1-a,a,1-a,b,1-b) for a in range(2) for b in range(2)):
    edges = {(0,1),(1,2),(2,3),(4,5)}
    rows = [bits(j for j in range(6) if j != i and
                 ((tuple(sorted((i,j))) in edges) ^ (shores[i] != shores[j])))
            for i in range(6)]
    assert is_path6(rows)

summary = Counter()
for a in range(35):
    for b in ids(D[a]):
        for c in ids(D[b] & ~(1 << a) & ~D[a]):
            for d in ids(D[c] & ~bits((a,b,c)) & ~D[a] & ~D[b]):
                p = bits((a,b,c,d))
                U = p | union(D,p)
                mx = max((D[v] & U).bit_count() for v in ids(F ^ U))
                assert mx < 3
                # All retained vertices must now be in U. Can its base
                # 3-core contain the four required retained path vertices?
                S = U
                sizes = [S.bit_count()]
                while True:
                    T = bits(v for v in ids(S) if (D[v] & S).bit_count() >= 3)
                    if T == S:
                        break
                    S = T
                    sizes.append(S.bit_count())
                assert (p & S) != p
                summary[(mx,tuple(sizes),(p & S).bit_count())] += 1
print("all directed P4s: (max outside degree into U, base 3-core peeling sizes, path vertices left):",
      dict(summary), flush=True)

word = "A-----B-B----B-BBBBB-BBBBBBBBBBBBBB"
assert len(word) == 35
live = [i for i in range(35) if word[i] != '-']
n = len(live)
G = [bits(j for j,v in enumerate(live) if u != v and
          ((not (M[u] & M[v])) ^ (word[u] != word[v]))) for u in live]
full = (1 << n) - 1
s = 1
while (t := s | union(G,s)) != s:
    s = t
assert s == full
closed = [r | (1 << i) for i,r in enumerate(G)]
p6 = 0
for q in combinations(range(n),6):
    Q = bits(q)
    if sorted((G[v] & Q).bit_count() for v in q) != [1,1,2,2,2,2]:
        continue
    s = 1 << q[0]
    while (t := s | (union(G,s) & Q)) != s:
        s = t
    p6 += s == Q
print("word:",word,"order:",n,"edges:",sum(map(int.bit_count,G))//2,
      "induced P6 six-sets:",p6,
      "minimum safe starts over cop triples:",
      min((full & ~(closed[i]|closed[j]|closed[k])).bit_count()
          for i,j,k in combinations_with_replacement(range(n),3)), flush=True)

# W_t(C) is the robber mask from which cops to move can force capture
# within t cop turns. Product-neighbourhood ORs allow independent moves,
# including passing and sharing vertices. Count unordered cop multisets.
def game(h):
    dims = (n,)*h
    imm = np.zeros(dims,dtype=np.uint64)
    win = np.zeros_like(imm)
    for axis in range(h):
        shape = [1]*h
        shape[axis] = n
        imm |= np.array(closed,dtype=np.uint64).reshape(shape)
        win |= np.array([1<<i for i in range(n)],dtype=np.uint64).reshape(shape)
    I = tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),h)))
    counts = []
    first = None
    while True:
        w = win[I]
        counts.append(sum(int(x).bit_count() for x in w))
        if first is None and np.any(w == full):
            first = (len(counts)-1,tuple(V[live[int(z[np.flatnonzero(w == full)[0]])]] for z in I))
        if np.all(w == full):
            break
        # r is losing after a noncapturing cop move iff every legal
        # robber response, including passing, is already in win.
        pre = np.zeros_like(win)
        for r,mask in enumerate(closed):
            pre |= np.where((win & np.uint64(mask)) == mask,np.uint64(1<<r),np.uint64(0))
        for axis in range(h):
            old = pre.swapaxes(0,axis)
            new = np.empty_like(old)
            for i,mask in enumerate(closed):
                new[i] = np.bitwise_or.reduce(old[list(ids(mask))],axis=0)
            pre = new.swapaxes(0,axis)
        nxt = imm | pre
        assert np.all((win & nxt) == win)
        if np.array_equal(nxt,win):
            break
        win = nxt
    print("cops",h,"winning (cop multiset,robber) counts from t=0:",counts,
          "fixed-point evasion states:",n*len(I[0])-counts[-1],
          "fastest guaranteed capture (turn,placement):",first,flush=True)
for h in (1,2,3):
    game(h)
```
