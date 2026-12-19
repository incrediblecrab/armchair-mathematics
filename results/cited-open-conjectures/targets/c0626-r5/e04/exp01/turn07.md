```python
from itertools import product
from collections import Counter
import numpy as np

# Exactly ten types have m_i >= 48. By turn 6 the remaining two must
# each have m_i <= 15, and all m_i <= 63. Consequently at most three
# of the ten have m_i < 56: 10*63+2*15-4*8 = 628 < 635.
# Test all placements of up to three unpromoted types, with no
# restrictions on either the reduced or the upstairs labels.
# At packet size 8 upstairs the ten capacities are 6 or 7 in C8^5.

def subset_xors(xs):
    a = [0]
    for x in xs:
        a += [y ^ x for y in a]
    return a

FULL = (1 << 32)-1
def images(A):
    if not (A[0]&1) or not all(A):
        return
    def visit(h,xs):
        if len(h) == 4:
            yield h,xs
            return
        s = len(xs)
        for v in range(32):
            nxt = [x^v for x in xs]
            if all(A[s+i]>>x&1 for i,x in enumerate(nxt)):
                yield from visit(h+(v,),xs+nxt)
    yield from visit((),[0])

weight = [s.bit_count() for s in range(1024)]
byw = [[s for s in range(1024) if weight[s]==i] for i in range(11)]
test = [s for s in range(1024) if weight[s]<=3] + [1023]
bit = [1<<i for i in range(len(test))]
alltests = (1 << len(test))-1
# A count of 7 is available iff its type is not among the unpromoted.
permitted = [sum(b for T,b in zip(test,bit) if not T&s) for s in range(1024)]
hist = Counter()
first = {}
mod4 = mod8 = 0
for extra,expect in [((7,11,13,14),204),((7,11,19,35),1)]:
    p = (0,1,2,4,8,16) + tuple(x>>1 for x in extra)
    px = subset_xors(p)
    A = [FULL]*16
    for u,x in enumerate(px):
        if x or weight[u]%2:
            continue
        carry = sum(((sum((p[i]>>j)&1 for i in range(10) if u>>i&1)//2)&1)<<j
                    for j in range(5))
        for t in (4,20):
            z = (t-weight[u])//2
            if 0 <= z <= 10:
                for s in byw[z]:
                    A[u>>6] &= ~(1<<(carry^px[s]))
    parents = list(images(A))
    assert len(parents)==expect
    mod4 += 15*len(parents)
    orbit_hist = Counter()
    for h,_ in parents:
        high = (0,)*6+h
        g = [[((a>>j)&1)+2*((b>>j)&1) for j in range(5)] for a,b in zip(p,high)]
        # For a C8 solution write c_i+4*1_{i in Z}, 0<=c_i<4.
        # At fixed four extra digits, all six pivot digits modulo 4 are
        # uniquely determined by the five coordinates and the length.
        # F[u][v] encodes every placement permitting a solution when
        # the xor of the top bits of the odd extra types equals v.
        F = [[0]*32 for _ in range(16)]
        for e in product(range(4),repeat=4):
            se = [sum(e[i]*g[6+i][j] for i in range(4)) for j in range(5)]
            piv = tuple((-a)%4 for a in se)
            c = ((-sum(e)-sum(piv))%4,)+piv+e
            carry = sum((((se[j]+piv[j])//4)&1)<<j for j in range(5))
            threes = sum(1<<i for i,v in enumerate(c) if v==3)
            u = sum((v&1)<<i for i,v in enumerate(e))
            row = F[u]
            for t in (8,40):
                left = t-sum(c)
                assert left%4==0
                if 0 <= left <= 40:
                    for z in byw[left//4]:
                        row[carry^px[z]] |= permitted[threes&z]
        # All other high assignments already succeed even with cap 6
        # throughout, so cannot survive at any promoted capacity.
        A8 = [sum(1<<v for v in range(32) if not row[v]&bit[-1]) for row in F]
        for k,xs in images(A8):
            mod8 += 15
            passed = 0
            for u,v in enumerate(xs):
                passed |= F[u][v]
            missing = (alltests ^ passed) & (bit[-1]-1)
            while missing:
                b = missing & -missing
                missing -= b
                T = test[b.bit_length()-1]
                d = weight[T]
                hist[d] += 15
                orbit_hist[d] += 1
                if d not in first:
                    # Independent reachability check on 8-term packets.
                    cap = [7-(T>>i&1) for i in range(10)]
                    R = np.zeros((41,8,8,8,8,8),dtype=bool)
                    R[(0,)*6] = True
                    for i,row in enumerate(g):
                        gg = tuple(row[j]+4*((( (0,)*6+k)[i]>>j)&1) for j in range(5))
                        for _ in range(cap[i]):
                            R[1:] |= np.roll(R[:-1],gg,axis=(1,2,3,4,5))
                    assert not R[(8,0,0,0,0,0)] and not R[(40,0,0,0,0,0)]
                    first[d] = (p,high,(0,)*6+k,cap)
    print("orbit, survivors (C8 lift, unpromoted placements) by size before orbit weight:",
          extra,sorted(orbit_hist.items()),flush=True)
assert mod4==3075 and mod8==708135
print("normalized parents C4 / C8 with cap 6:",mod4,mod8)
print("remaining (C8 assignment, placement) for 0,1,2,3 unpromoted:",
      [hist[i] for i in range(4)])
print("first residual packet core by unpromoted count:",first)
```
