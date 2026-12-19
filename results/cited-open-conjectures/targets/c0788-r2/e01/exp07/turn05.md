```python
from itertools import permutations
from random import Random
from collections import Counter
from math import gcd

def template(m, u):
    # Each sign gets m-1 pure blocks, all containing one label 0.
    A = (m-1)//2
    B = m-1-A
    left = (m-A-B, m-2*A, m-A-B, m-2*B)
    assert min(left) >= 0 and sum(left) == 4 and left[0] == 1
    slots = [j for j in range(4) for _ in range(left[j])]
    # One positive leftover, two distinct reflected leftover slots, and w.
    return A, B, next((p,r,s) for p in slots for r,s in permutations(slots,2)
                      if (u+p-r-s) % 4 == 0)

def choose_blocks(m, values):
    assert len(values) == 2*m-1
    # Bit r in row k means k disjoint blocks attain residue r in C_m.
    mask = (1 << m)-1
    dp = [1] + [0]*m
    history = []
    for i, t in enumerate(values):
        history.append(dp.copy())
        for k in range(min(m,i+1),0,-1):
            z = dp[k-1]
            dp[k] |= ((z << t) & mask) | (z >> (m-t))
        if dp[m] & 1:
            break
    assert dp[m] & 1
    k, r, selected = m, 0, []
    for i in reversed(range(len(history))):
        if (history[i][k] >> r) & 1:
            continue
        selected.append(i)
        k -= 1
        r = (r-values[i]) % m
        assert (history[i][k] >> r) & 1
    assert (k,r) == (0,0)
    return selected

def parallel_witness(m, a, b, u, v):
    n = 4*m
    A, B, (p,r,s) = template(m,u)
    # Packet labels 0..3 positive, 4..7 reflected, 8 the extra point.
    blocks = []
    for off in (0,4):
        for j,ct in ((1,A),(3,B)):
            blocks += [(off,off+2,off+j,off+j)]*ct
    blocks.append((p,4+r,4+s,8))
    uses = Counter(i for block in blocks for i in block)
    assert uses[8] == 1 and all(uses[i] <= m for i in range(8))

    # In the shear y' = y-2*b*x, each packet has a fixed height.
    h = [4*z-2*b*j for j,z in enumerate(a)]
    heights = h + [1-z for z in h] + [2+4*v-2*b*u]
    bases = list(range(4)) + [-j for j in range(4)] + [u]
    vals = []
    for block in blocks:
        X = sum(bases[i] for i in block)
        Y = sum(heights[i] for i in block)
        assert X%4 == Y%4 == 0
        vals.append((Y//4)%m)
    selected = choose_blocks(m,vals)
    k = Counter(i for t in selected for i in blocks[t])
    assert sum(k.values()) == n
    X = sum(k[i]*bases[i] for i in range(9)) + 4*sum(
        (1 if i<4 else -1)*(k[i]*(k[i]-1)//2) for i in range(8))
    assert X%4 == 0
    partial = next((i for i in range(8) if 0<k[i]<m), None)
    if m>1:
        assert partial is not None
    pts = []
    for i in range(8):
        sign, j = (1 if i<4 else -1), i%4
        idx = range(k[i])
        if i == partial:
            delta = (-sign*(X//4))%m
            z,rem = divmod(delta,k[i])
            idx = [t+z+(t>=k[i]-rem) for t in idx]
            assert idx[-1]<m
        for t in idx:
            pts.append(((sign*(j+4*t))%n,
                        ((i>=4)+sign*(4*a[j]+8*b*t))%n))
    if k[8]:
        pts.append((u,(2+4*v)%n))
    sums = tuple(map(sum,zip(*pts)))
    assert len(pts) == len(set(pts)) == n and all(y%n == 0 for y in sums)
    return k[8], sums

for m in range(1,4097):
    for u in range(4):
        template(m,u)
print("Valid leftover templates:",4096*4,
      "representatives for odd/even m and u=0..3:",
      [[template(m,u)[2] for u in range(4)] for m in (3,4)],flush=True)

rng = Random(260304)
out = Counter()
for m in (*range(1,97),127,128,255,256):
    for U in range(4):
        u = 4*rng.randrange(m)+U
        for kind in ("two rows","constant intercept","general"):
            b = 0 if kind == "two rows" else rng.randrange(m//gcd(2,m))
            a = ([0]*4 if kind == "two rows" else
                 [rng.randrange(m)]*4 if kind == "constant intercept" else
                 [rng.randrange(m) for _ in range(4)])
            eps, sums = parallel_witness(m,a,b,u,rng.randrange(m))
            out[kind,eps] += 1
            if kind == "two rows":
                assert eps == 1
print("Explicit parallel witnesses by profile and use of w:",sorted(out.items()))
print("Parallel example m=5, a=(0,0,0,0), b=0, u=13, v=3: eps, integer sum =",
      parallel_witness(5,[0]*4,0,13,3))
```
