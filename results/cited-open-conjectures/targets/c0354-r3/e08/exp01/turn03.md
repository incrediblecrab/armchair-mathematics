```python
from math import comb
from time import monotonic
from pathlib import Path
import numpy as np

start = monotonic()
P = 4305482709
pc = int.bit_count

def S(d, k):
    return sum(comb(d, j) for j in range(min(k, d) + 1))

# Encode a rank-k cut containing the first h three-bit prefix classes by
# i=8(k-1)+h. All traces may be filled through rank 7: every occupied
# self-compatible right segment has top rank <=13, and 7+13 <= min R.
menu = {}
for k in range(27):
    for h in range(9):
        c = tuple(max(-1, min(23, k-1-pc(t)+int(t >= 8-h))) for t in range(8))
        y = sum(S(23, v) for v in c)
        assert y not in menu or menu[y] == c
        menu[y] = c
def union(c, e):
    return max((pc(t|u)+min(23, c[t]+e[u])
                for t in range(8) for u in range(8) if c[t]>=0 and e[u]>=0), default=-1)
def y8(i):
    k, hm1 = divmod(i-1, 8)
    k, h = k+1, hm1+1
    return S(26,k-1) + sum(comb(23,k-pc(t)) for t in range(8-h,8))
def y2(j):
    return S(25,j//2) + S(25,(j-1)//2)
grid = range(56,101)
assert {y for y,c in menu.items() if y >= S(26,7) and union(c,c)<=25} == {y8(i) for i in grid}
for i in grid:
    for j in grid:
        u = union(menu[y8(i)],menu[y8(j)])
        assert all((u <= b) == (i+j <= 8*b) for b in range(20,26))
    t, s = divmod(i,4)
    assert 4*y8(i) <= (4-s)*y2(t)+s*y2(t+1)
    if not s:
        assert y8(i) == y2(t)
assert all(y2(j+1)-y2(j) >= y2(j)-y2(j-1) for j in range(15,25))
print("exact radius encoding and convex half-rank majorant verified:",
      len(menu), "menu sizes;", len(grid), "central sizes", flush=True)

# r=i/8. The polytope r_z+r_w<=25-|z union w|, r_z>=7 has
# half-integral vertices: tight edges alternate signs; a fixed lower bound,
# self-loop or odd cycle pins the value in each full-rank component.
# The convex upper interpolation attains its maximum at such a vertex,
# where it equals the menu size. Among maximizers maximize sum(r) as well.
# For a_z=25-|z|-2r_z this gives a coordinatewise minimal function with
# a_z+a_w >= dist(z,w). Minimality implies a(z)=max_w(dist(z,w)-a(w)):
# there is a tight partner for each z. Thus a is 1-Lipschitz. Since
# dist(z,w)=5-dist(~z,w), the maximum is 5-a(~z). Conversely Lipschitz
# and this antipodal equality give all the pair inequalities.
# All a are integers from 0 to 5. Sort equal-rank traces towards earlier
# shared coordinates, aligning the right sizes with the shifted left x.
low = sorted((z for z in range(32) if pc(z)<=2), key=lambda z:(pc(z),z))
children = {z:[z^(1<<i) for i in range(5) if z>>i&1] for z in low}
earlier = {z:[z^(1<<i)^(1<<h) for i in range(5) if z>>i&1
              for h in range(i) if not z>>h&1] for z in low}
cross = {z:[w for w in low if w<z and pc(z)==pc(w)==2 and not z&w] for z in low}
a = [-1]*32
ys = []
totals = []
enumerated = 0
def enumerate_right(n):
    global enumerated
    if n == len(low):
        enumerated += 1
        radius2 = [25-pc(z)-a[z] for z in range(32)]
        y = [y2(j) for j in radius2]
        if sum(y)*386 >= 32*P:
            ys.append(y)
            totals.append(radius2)
        return
    z = low[n]
    lo, hi = 0,5
    for w in children[z]:
        lo,hi = max(lo,a[w]-1),min(hi,a[w]+1)
    for w in earlier[z]:
        lo = max(lo,a[w])
    for w in cross[z]:
        lo,hi = max(lo,4-a[w]),min(hi,6-a[w])
    for v in range(lo,hi+1):
        a[z],a[z^31] = v,5-v
        enumerate_right(n+1)
enumerate_right(0)
print("sorted integral antipodal Lipschitz profiles:", enumerated,
      "passing necessary right-total filter:",len(ys), flush=True)

path = Path("/tmp/trace36-cmy9o9bn/left.npy")
if not path.is_file():
    print("prior left rows unavailable; right enumeration can be replayed independently")
else:
    X = np.load(path).astype(np.int64)
    assert X.shape == (1458,32)
    Y = np.array(ys,dtype=np.int64)
    R2 = np.array(totals,dtype=np.int64)
    Z = np.arange(32)
    pcount = np.array([pc(z) for z in range(32)])
    bounds = 25-pcount[Z[:,None]|Z]
    assert all(np.all(j[:,None]+j <= 2*bounds) for j in R2)
    left_order = sorted(range(32),key=lambda z:(pc(z),-z))
    U = np.full((33,33),-1)
    U[1:,1:] = [[pc(v|w) for w in left_order] for v in left_order]
    U = np.maximum.accumulate(np.maximum.accumulate(U,axis=0),axis=1)
    assert all(np.all(U[x[:,None],x] <= 3+pcount[Z[:,None]&Z]) for x in X)
    hist = {}
    second = 0
    winner = None
    high = 0
    for s in range(0,len(Y),128):
        scores = X @ Y[s:s+128].T
        v = int(scores.max())
        hist[v] = hist.get(v,0)+1
        below = scores[scores<P]
        if below.size:
            second = max(second,int(below.max()))
        high += int((scores>=P).sum())
        if winner is None or v>winner[0]:
            i,j = np.unravel_index(scores.argmax(),scores.shape)
            winner = v,int(i),s+int(j)
    v,i,j = winner
    x,y,r = X[i].tolist(),Y[j].tolist(),R2[j].tolist()
    occ = [z for z in range(32) if x[z]*y[z]]
    mi = (37,None)
    mz = (37,None)
    for z in occ:
        for w in occ:
            if w>z: continue
            ul = max(pc(b|c) for b in left_order[:x[z]] for c in left_order[:x[w]])
            ur = max((b|c)+min(25,(r[z]-b)//2+(r[w]-c)//2) for b in (0,1) for c in (0,1))
            mi = min(mi,(5+pc(z&w)-ul,(z,w)))
            mz = min(mz,(31-pc(z|w)-ur,(z,w)))
    assert mi[0]>=2 and mz[0]>=6 and sum(b*c for b,c in zip(x,y))==v
    print("left x right pairs evaluated:", len(X)*len(Y), "maximum:",v,
          "pairs attaining or exceeding benchmark:",high, "best strictly below:",second)
    print("winner direct minimum intersection / common omissions:",mi,mz)
    print("winning trace pairs in mask order:",list(zip(x,y)))
print("elapsed:", round(monotonic()-start,2))
```
