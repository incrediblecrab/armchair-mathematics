```python
from itertools import product
from math import comb
import numpy as np
from sympy import isprime

n = 8224
assert all(isprime(p) for p in (8221, 8219, 4111, 8209, 2053, 4099))

# Replay the zero-strip seed independently of the earlier research log.
# Degree <= 8220 makes every shifted difference of order >= 8221 vanish.
# Modulo p use (S-1)^p = S^p-1.
counts = [0, 0, 0]
seed = []
for w in product((0, 1), repeat=15):
    l, r, m = w[:6], w[6:12], w[12:]
    if any((r[i+2]-l[i]) % 8221 for i in range(4)):
        continue
    counts[0] += 1
    g = [y-x for x,y in zip(l,r)]
    if any((g[i]-2*g[i+1]+g[i+2]) % 8219 for i in range(4)):
        continue
    counts[1] += 1
    if any((l[i]-2*m[i]+r[i+3]) % 4111 for i in range(3)):
        continue
    counts[2] += 1
    seed.append(w)
assert seed == [(0,)*15, (1,)*15]
print("15 seed bits: survivors at 8221, 8219, 4111:", counts)

def col(d,i):
    return tuple((-1 if (i-j)%2 else 1)*comb(d,i-j) if 0 <= i-j <= d else 0
                 for j in range(4))

def scale(v,c):
    return tuple(c*x for x in v)

one = sum(1 << (16*j) for j in range(4))
U = np.uint64
def add(a,b,p):
    z = a+b
    flags = ((z+U((32768-p)*one)) & U(32768*one)) >> U(15)
    return z-flags*U(p)

def words(cols,domains,p,sign=1):
    v = np.zeros(1,dtype=np.uint64)
    for c,domain in zip(cols,domains,strict=True):
        v = np.concatenate([
            add(v,U(sum((sign*h*x % p)<<(16*j) for j,x in enumerate(c))),p)
            for h in domain
        ])
    return v

def collisions(l,r):
    order = np.argsort(r)
    sr = r[order]
    lo = np.searchsorted(sr,l)
    hi = np.searchsorted(sr,l,"right")
    total = int((hi-lo).sum())
    assert total < 1000, total
    return [(int(i),int(j)) for i in np.flatnonzero(hi>lo) for j in order[lo[i]:hi[i]]]

# Complement to normalize the 15 seed bits to zero. At 8209 the four
# differences reduce to D^12 h for h_i=F(8209+i)-F(i), 0<=i<=15.
J = [col(12,i) for i in range(16)]
domains = [(0,1)]*6 + [(0,1,-1)]*4 + [(0,-1)]*6
L = words(J[:8],domains[:8],8209)
R = words(J[8:],domains[8:],8209,-1)
hits = collisions(L,R)
assert hits == [(0,0)]
print("8209: h assignments tested",len(L)*len(R),"surviving",len(hits),"(h=0)")

# At 2053 the block sum inside D^9 is
# F(i)+F(i+3)+6F(4106+i)-4(F(2053+i)+F(6159+i)).
J = [tuple(x+y for x,y in zip(col(9,k),col(9,k-3))) for k in range(6,10)]
J += [scale(col(9,i),6) for i in range(13) if i not in (5,6,7)]
L = words(J,[(0,1)]*len(J),2053)
R = words([scale(col(9,i),4) for i in range(13)],[(0,1,2)]*13,2053)
hits = sorted(collisions(L,R))
assert hits == [(0,0),(0,(3**13-1)//2),(0,3**13-1)]
print("2053: binary assignments",len(L),"ternary assignments",len(R),
      "matching mixed-radix codes",hits,"ordered Boolean lifts",2**13+2)

# At 4099, D^23 acts on F(i)-2F(4099+i)+F(8198+i).
# The 2053 and 6159 strips have zero coefficients, so none of their
# 8194 assignments is discarded or set to a default value here.
known_zero = set(range(16)) | set(range(4106,4119)) | set(range(8209,8225))
unknown = [(base+i,scale(col(23,i),weight))
           for base,weight in ((0,1),(4099,-2),(8198,1))
           for i in range(27) if base+i not in known_zero]
assert len(unknown)==36 and len({i for i,c in unknown})==36
J = [v for i,v in unknown]
L = words(J[:18],[(0,1)]*18,4099)
R = words(J[18:],[(0,1)]*18,4099,-1)
hits = collisions(L,R)
assert hits == [(0,0)]
known_zero.update(i for i,c in unknown)
assert known_zero == set(range(27)) | set(range(4099,4126)) | set(range(8198,8225))
print("4099: binary assignments tested",len(L)*len(R),"surviving",len(hits))
print("Verified from degree alone, up to complement: F=0 on [0,26], [4099,4125], [8198,8224].")
```
