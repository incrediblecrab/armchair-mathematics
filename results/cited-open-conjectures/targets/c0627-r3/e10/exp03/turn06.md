```python
from itertools import combinations_with_replacement
from math import comb
import numpy as np

M = 4096
I = np.arange(M)
E = [4**i for i in range(6)]
c = sum(E)
def add(x,y):
    return x ^ y ^ ((x & y & 0x555) << 1)
def neg(x):
    return x ^ ((x & 0x555) << 1)
def seed(reps):
    return [v for g,m in zip(reps,(3,3,3,3,2,2)) for v in (g,c-g) for _ in range(m)]
def dp(S):
    a = np.zeros((29,M),dtype=np.int64)
    a[0,0] = 1
    for v in S:
        a[1:] += a[:-1][:,add(I,neg(v))]
    assert all(int(r.sum()) == comb(len(S),j) for j,r in enumerate(a))
    return a

S = seed([0]+E[:5])
a = dp(S)
H = [set(map(int,np.flatnonzero(r==0))) for r in a]
# Strengthen the exclusion: drop the missing-24 requirement altogether.
# With n additions of total s, every j-subsum must be in H[4+j],
# and its complement in the additions must be in H[4+n-j].
def count_free(n):
    count,first = 0,None
    for s in sorted(H[4+n]):
        A = [H[4+j] & {add(s,neg(y)) for y in H[4+n-j]} for j in range(n+1)]
        options = sorted(A[1])
        def visit(U, rows, total, lo):
            nonlocal count,first
            if len(U)==n:
                if total==s:
                    count += 1
                    if first is None:
                        first = U
                return
            opts = [add(s,neg(total))] if len(U)==n-1 else options
            for x in opts:
                if x < lo or x not in A[1]:
                    continue
                moved = []
                for j,row in enumerate(rows,1):
                    v = {add(y,x) for y in row}
                    if not v <= A[j]:
                        break
                    moved.append(v)
                else:
                    nxt = [rows[0]]+[rows[j]|moved[j-1] for j in range(1,len(rows))]+[moved[-1]]
                    visit(U+(x,),nxt,add(total,x),x)
        visit((),[{0}],0,0)
    if first is not None:
        b = dp(S+list(first))
        assert b[28,0]==0
        return count,first,int(b[24].min())
    return count,None,None

for n in range(6,14):
    result = count_free(n)
    print("invertible seed, zero-28-only: n, count, first, min N24(first):",n,*result,flush=True)
    if not result[0]:
        break

# Last singular kernel whose zero-28-only cutoff from the full-layer test
# exceeded seven. Q=C2. Test whether seven additions can avoid zero 28.
k = 682
def rep(x):
    return min(x,add(x,k))
def ha(x,y):
    return rep(add(x,y))
def hn(x):
    return rep(neg(x))
h = [{rep(v) for v in row if add(v,k) in row} for row in H]
assert not h[11] and len(h[10])==1 and 0 not in h[8]
s6, = h[10]
opts = sorted(h[5] & {ha(s6,hn(y)) for y in h[9]})
# Seven additions of total in the image are killed by full layer 11.
# Otherwise deleting any out-of-image term gives the same six-sum s6.
# All out-of-image terms are thus identical, and four identical terms
# would contribute zero to a seed zero 24. Only one or three are possible.
# For one, the other six are in the image; for three, the other four are.
# In both cases each inner x lies in opts, by removing x from a six-sum.
doubleH = {rep(add(v,v)) for v in range(M)}
for m in (1,3):
    passed = []
    for U in combinations_with_replacement(opts,7-m):
        rows = [{0}]
        for x in U:
            move = [{ha(y,x) for y in row} for row in rows]
            rows = [rows[0]]+[rows[j]|move[j-1] for j in range(1,len(rows))]+[move[-1]]
        total, = rows[-1]
        if m==1 and total!=s6:
            continue
        if any(not row<=h[4+j] for j,row in enumerate(rows)):
            continue
        z = None
        if m==3:
            z = ha(s6,hn(total))  # sum of two identical outside terms
            if ha(z,z)!=0 or z in doubleH:
                continue
            if any(not {ha(v,z) for v in row}<=h[6+j] for j,row in enumerate(rows)):
                continue
        passed.append((U,z))
    print("K=682, n=7, outside multiplicity, options, survivors, first:",
          m,opts,len(passed),passed[:1],flush=True)

# Order-16 control at six additions: zero 28 alone need not exist.
T = seed([0,E[0],E[1],E[2],E[0]+E[1],E[0]+E[2]])
b = dp(T+[E[3]]*3+[E[4]]*3)
print("order-16 inner length 38 control, N28, min N24:",int(b[28,0]),int(b[24].min()))
```
