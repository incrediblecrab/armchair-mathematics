```python
import itertools, time
from functools import lru_cache
from collections import Counter

# If many labels agree with one affine C4^4 -> C4^2 graph, shear it
# to zero. Test the resulting flat core for a common free rank-two
# subgroup in its 8-, 12-, and 16-sum layers, regardless of the labels
# of the remaining terms. Compute the sharp size cutoff for this test.
def add(a,b):
    return a ^ b ^ (((a & b) & 0x555) << 1)
def neg(a):
    return a ^ ((a & 0x555) << 1)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

V3 = range(64)
FULL = (1 << 64)-1
x3 = [sum(((x>>i)&1) << (2*i) for i in range(3)) for x in range(8)]
# Rotating a 64-bit support under addition; use 8-bit chunks.
rot = []
for a in V3:
    tab = []
    for c in range(8):
        t = [0]*256
        for m in range(1,256):
            b = m & -m
            t[m] = t[m-b] | (1 << add(a,8*c+b.bit_length()-1))
        tab.append(t)
    rot.append(tab)
def shift(m,a):
    r = 0
    for t in rot[a]:
        r |= t[m&255]
        m >>= 8
        if not m: break
    return r
@lru_cache(100000)
def mink(a,b):
    if not a or not b: return 0
    if a.bit_count()+b.bit_count()>64: return FULL
    if a.bit_count()>b.bit_count(): a,b=b,a
    s = 0
    for i in bits(a):
        s |= shift(b,i)
        if s==FULL: break
    return s

p3 = [3**i for i in range(8)]
profiles = [tuple(i//p%3 for p in p3) for i in range(6561)]
weight = [sum(p) for p in profiles]
half = []
for p in profiles:
    D = [1]
    for x,n in zip(x3,p):
        for _ in range(n):
            D.append(0)
            for k in range(len(D)-1,0,-1):
                D[k] |= shift(D[k-1],x)
    half.append(D)
# Quotient by the 48 cube symmetries acting identically on the halves.
perms = []
for pi in itertools.permutations(range(3)):
    for t in range(8):
        perms.append([p3[t ^ sum(((x>>i)&1)<<pi[i] for i in range(3))]
                      for x in range(8)])
ims = [[sum(m*v for m,v in zip(p,perm)) for p in profiles] for perm in perms]
by_min = {}
for i in range(6561):
    by_min.setdefault(min(row[i] for row in ims), []).append(i)
by_w = [[i for i in range(6561) if weight[i]==w] for w in range(17)]
orbs = []
for a,orb in by_min.items():
    stab = [row for row in ims if row[a]==a]
    by_second_weight = [[] for _ in range(17)]
    for b in range(6561):
        if all(row[b]>=b for row in stab):
            count = len(orb)*len({row[b] for row in stab})
            by_second_weight[weight[b]].append((b,count))
    orbs.append((a,by_second_weight))

subgroups = set()
for a in range(256):
    if not a&85: continue
    for b in range(a+1,256):
        if not b&85 or (a&85)==(b&85): continue
        K = [0]*4
        for u in (0,a,add(a,a),neg(a)):
            for v in (0,b,add(b,b),neg(b)):
                z = add(u,v)
                K[z>>6] |= 1<<(z&63)
        subgroups.add(tuple(K))
assert len(subgroups)==560
by_high = sorted(subgroups, key=lambda K: sum(bool(s) for s in K))
flat = [K[0] for K in by_high if not any(K[1:])]
def test(a,b):
    A,B = half[a],half[b]
    def common(res):
        c = FULL
        for k in (16,8,12):
            u = 0
            for j in range(res,min(k,len(B)-1)+1,4):
                if k-j < len(A):
                    u |= mink(A[k-j],B[j])
                    if u & c == c: break
            c &= u
            if not c: break
        return c
    s = common(0)
    if not s&1: return False
    if any(s&g==g for g in flat): return True
    candidates = [K for K in by_high if s&K[0]==K[0]]
    for r in (2,1,3):
        if not candidates: return False
        t = common(r)
        candidates = [K for K in candidates if t&K[r]==K[r]]
    return bool(candidates)

wholecounts = [1]
for _ in range(16):
    wholecounts = [sum(wholecounts[max(i-2,0):i+1]) for i in range(len(wholecounts)+2)]
start = time.monotonic()
for n in range(32,16,-1):
    total = reps = bad = 0
    example = None
    for a,by_b in orbs:
        w = n-weight[a]
        if not 0<=w<=16: continue
        for b,m in by_b[w]:
            total += m
            reps += 1
            if not test(a,b):
                bad += m
                if example is None: example = profiles[a]+profiles[b]
    assert total==wholecounts[n]
    print("core size", n, "labelled", total, "diagonal orbits", reps,
          "no common kernel", bad, "first failure", example,
          "elapsed", round(time.monotonic()-start,1), flush=True)
    if bad: break
```
