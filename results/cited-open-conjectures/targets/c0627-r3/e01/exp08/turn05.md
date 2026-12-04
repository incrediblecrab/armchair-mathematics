```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import reduce
from operator import xor
from math import factorial
import numpy as np
from sympy import Matrix

# Close the small dyadic rank not covered by the rank-4 and rank-5 scans.
r = 3
V = range(8)
P = [16**i for i in range(4)]
a = [1 + sum(P[i+1] for i in range(r) if v >> i & 1) for v in V]
parity = sum(P)
firsts, cycles = Counter(), Counter()
full_failures = []
for H in combinations(V, 6):
    if not reduce(xor, H):
        continue
    digits = {0}
    for v in H:
        digits |= {s+a[v] for s in digits}
    bucket = defaultdict(list)
    for s in digits:
        bucket[s & parity].append(s)
    def step(R):
        return frozenset((c+s)//2 for c in R for s in bucket[c & parity])
    def accepts(R):
        return any(c % 16 == r for c in R)
    R = frozenset({0})
    n = 0
    while True:
        T = step(R)
        n += 1
        if accepts(T):
            first = n
            break
        if R == T:
            first = None
            break
        R = T
    firsts[first] += 1
    if first is not None and first <= 3:
        continue
    for v in set(V)-set(H):
        R = frozenset(j*a[v] for j in range(4))
        seen = {}
        n = 0
        while first is None or n+1 < first:
            R = step(R)
            n += 1
            if n < 3:
                continue
            if R in seen:
                cycles[seen[R],n-seen[R]] += 1
                break
            seen[R] = n
            if not accepts(R):
                full_failures.append((H,v,n))
print("rank 3 heavy first exponents, full failures, light cycles:",
      dict(firsts),full_failures,dict(cycles))

# Generalize the *permanent* rank-5 obstruction to every odd rank:
# H contains r opposite pairs (u_i,0), (1-u_i,1). Complement the entire
# cube if necessary so the light vertex is (w,0). Write z_i=x_i-y_i
# for bottom minus top multiplicities, and j for the light count.
# With M having columns (1,u_i), we need
# Mz=-j(1,w) mod q, and sum(z)=rq-j mod 2q so top count is 0 mod q.
# A chosen z lifts to valid counts iff rq-j lies between sum|z| and
# 2r(q-1)-sum|z| with the correct parity.
def lift(z, q, j):
    r = len(z)
    assert (r*q-j-sum(z)) % (2*q) == 0
    x = [max(t,0) for t in z]
    y = [max(-t,0) for t in z]
    gap = r*q-j-sum(x)-sum(y)
    assert gap >= 0 and gap % 2 == 0
    add = gap//2
    for i in range(r):
        take = min(add, q-1-abs(z[i]))
        assert take >= 0
        x[i] += take
        y[i] += take
        add -= take
    assert add == 0
    return x,y

# If M is singular mod 2, an even nonempty dependent subset gives z_i
# equal to +/-q/2 there, with signs chosen to sum to q. No light needed.
# Otherwise j=0 forces z=0, which fails the top-count condition in odd
# rank. Use j=1: take shortest representatives of -M^{-1}(1,w) mod q.
# If the sum has the wrong parity modulo 2q, change the representative
# of a largest-magnitude coordinate. This costs at most q-2*max|z_i|.
# Thus sum|z_i| <= rq/2 both before and after repair, enough for q>=4.
# Exhaustively check the repair on *every* possible residue vector with
# sum -1 mod 16 in rank 7, a superset of the ones arising from cube bases.
r,q = 7,16
hist = Counter()
for start in range(0,q**(r-1),65536):
    ids = np.arange(start,start+65536,dtype=np.int32)
    z = np.empty((len(ids),r),dtype=np.int16)
    for i in range(r-1):
        z[:,i] = (ids >> (4*i)) & 15
    z[:,-1] = (-1-z[:,:-1].sum(axis=1)) % q
    z[z > q//2] -= q
    fix = np.flatnonzero((r*q-1-z.sum(axis=1)) % (2*q))
    col = np.abs(z[fix]).argmax(axis=1)
    z[fix,col] -= q*np.sign(z[fix,col])
    l1 = np.abs(z).sum(axis=1)
    assert np.all((r*q-1-z.sum(axis=1)) % (2*q) == 0)
    assert np.all(np.abs(z) < q)
    assert np.all((l1 <= r*q-1) & (r*q-1 <= 2*r*(q-1)-l1))
    hist["profiles"] += len(z)
    hist["parity repairs"] += len(fix)
    hist["max final L1"] = max(hist["max final L1"],int(l1.max()))
print("rank 7 q=16 complete residue-profile check:",dict(hist))

# Exact labeled support counts: after choosing m ordered distinct lower
# vertices spanning an affine d-flat, there are 2^d-m ways to stay in it.
for r in (3,5,7,9):
    N = 1 << (r-1)
    counts = {0:N}
    for m in range(1,r):
        nxt = Counter()
        for d,c in counts.items():
            if (1<<d)>m:
                nxt[d] += c*((1<<d)-m)
            if (1<<d)<N:
                nxt[d+1] += c*(N-(1<<d))
        counts = nxt
    assert all(c % factorial(r) == 0 for c in counts.values())
    need_one = counts[r-1]//factorial(r)
    heavy_ok = sum(counts.values())//factorial(r)-need_one
    print("r, antipodal supports needing exactly 0 / 1 light, full configurations:",
          r,heavy_ok,need_one,(heavy_ok+need_one)*(2*N-2*r))

# Concrete original-coordinate certificates for both branches in rank 7.
r,q = 7,16
for U,w,j in [([0,1,2,3,4,8,16],5,0), ([0]+[63^(1<<i) for i in range(6)],3,1)]:
    M = Matrix([[1]*r]+[[(v>>i)&1 for v in U] for i in range(r-1)])
    if not j:
        z = [8,8,8,-8,0,0,0]
    else:
        det = int(M.det())
        b = Matrix([1]+[(w>>i)&1 for i in range(r-1)])
        z = [int(-t*pow(det,-1,q))%q for t in M.adjugate()*b]
        z = [t-q if t>q//2 else t for t in z]
        if (r*q-j-sum(z))%(2*q):
            i = max(range(r),key=lambda i:abs(z[i]))
            z[i] += -q if z[i]>0 else q
    x,y = lift(z,q,j)
    H = U+[127^v for v in U]
    coord = [sum(t*((v>>i)&1) for t,v in zip(x+y+[j],H+[w])) for i in range(r)]
    assert sum(x+y)+j==r*q and all(t%q==0 for t in coord)
    print("U,det(M),light,light used,bottom counts,top counts,integer coordinate sums:",
          U,int(M.det()),w,j,x,y,coord)
```
