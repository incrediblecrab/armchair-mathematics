```python
from itertools import product
from math import gcd, prod
from collections import Counter
import numpy as np

n, m, u = 12, 2, -1
d = (1, 2, 3, 1, 2, 3)
y = (1, 2, 3, u, 2*u, 3*u)
cap = tuple(min(4*n//5, n//di) for di in d)
div = [t for t in range(1, n+1) if n % t == 0]
phi = {p: sum(gcd(b, p) == 1 for b in range(p)) for p in div}
ks = []
for k in product(*(range(v+1) for v in cap)):
    if sum(k) != n:
        continue
    z = k[1]+k[4]+2*(k[2]+k[5])
    B = k[3]+2*k[4]+3*k[5]
    ok = z % m == 0 and (z//m + (u-1)//m*B) % 6 == 0
    assert ok == (sum(a*b for a,b in zip(k,y)) % n == 0)
    if ok:
        ks.append(k)
K = np.array(ks, dtype=np.int16)
D = np.array(d, dtype=np.int16)
stats, stride_stats = Counter(), Counter()
left, length_count = [], Counter()

for L in product(*(range(v+1) for v in cap)):
    if sum(L) != 2*n+1:
        continue
    tag = "six-positive" if min(L) else "also-allow-empty"
    length_count[tag] += 1
    k = K[(K <= L).all(axis=1)]
    w = k*(np.array(L, dtype=np.int16)-k)
    lo = k*(k-1)//2
    # g_i = gcd(d_i*b_i,n); all associated strides have period n/g_i.
    gs = [[g for g in div if g % di == 0 and g*l <= n]
          for di,l in zip(d,L)]
    patterns = np.array(list(product(*gs)), dtype=np.int16)
    for start in range(0, len(patterns), 256):
        G = patterns[start:start+256, None, :]
        # If the horizontal sumset has stabilizer index t>1, its image
        # mod t is proper and aperiodic. Kneser's bound is then <= t-1.
        # An index interval of width w projects to exactly
        # 1+min(w,t/gcd(t,g_i)-1) residues, independently of stride unit.
        H = np.ones((len(G),len(k)), dtype=np.int16)
        for t in div[1:]:
            growth = np.minimum(w, t//np.gcd(t,G)-1).sum(axis=2)
            H = np.lcm(H, np.where(growth <= t-2, t, 1)).astype(np.int16)
        full = (H == 1).any(axis=1)
        # Actual stabilizer contains H*C_n. For arbitrary starts, force
        # each row's base contribution to vanish mod H and choose an
        # attainable index sum divisible by H/gcd(H,g_i).
        h = H[:,:,None]
        q = h//np.gcd(h,G)
        universal = (((k*D % h == 0) &
                      (((-lo) % q) <= w)).all(axis=2)).any(axis=1)
        assert np.all(~full | universal)
        for g, f, v in zip(G[:,0,:],full,universal):
            label = "full" if f else "subgroup" if v else "unresolved"
            stats[tag,label] += 1
            stride_stats[tag,label] += prod(phi[n//int(gi)] for gi in g)
            if not v and len(left) < 12:
                left.append((L,tuple(map(int,g))))

print("n,m,u; heights:", n,m,u,tuple(v%n for v in y))
print("height-feasible profiles before length filtering:",len(K))
print("length vectors:",dict(length_count))
print("(length,gcd-vector) counts:",dict(stats))
print("(length,actual-stride-vector) counts, b_i modulo n/d_i:",dict(stride_stats))
print("first unresolved (lengths, stride gcds):",left)

# Independent coefficient calculation directly on individual distinct
# points for one admissible tuple, counting n-point zero sums by j.
L = (5,4,4,5,4,3)
a, b = (2,1,3,7,5,0), (1,1,1,5,5,3)
points = [((di*(ai+bi*t))%n, yi%n, di-1)
          for di,yi,ai,bi,l in zip(d,y,a,b,L) for t in range(l)]
assert len({(x,y0) for x,y0,_ in points}) == len(points) == 2*n+1
dp = [Counter() for _ in range(n+1)]
dp[0][0,0,0] = 1
for i,(x,y0,z) in enumerate(points):
    for r in range(min(n,i+1),0,-1):
        for (X,Y,Z),count in dp[r-1].items():
            dp[r][(X+x)%n,(Y+y0)%n,Z+z] += count
by_j = {j: dp[n][0,0,j*m] for j in range(11)}
print("explicit example L,a,b:",L,a,b)
print("exact zero-sum subset counts by j:",by_j,"total:",sum(by_j.values()))
```
