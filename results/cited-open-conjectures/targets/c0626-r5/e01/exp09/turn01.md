```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import gcd
from random import Random

rng = Random(47065)
pairs = list(combinations(range(6), 2))

def capacities(q, mode):
    # Deficits from twelve capacities q-1 sum to 2q-7.
    left = 2*q-7
    f = [0]*12
    if mode == 0:
        while left:
            j = rng.randrange(12)
            if f[j] < q-1:
                f[j] += 1
                left -= 1
    else:
        order = list(range(12))
        rng.shuffle(order)
        for k,j in enumerate(order):
            lo = max(0, left-(11-k)*(q-1))
            hi = min(q-1, left)
            f[j] = hi if mode == 2 and rng.randrange(3) else rng.randint(lo,hi)
            left -= f[j]
    assert sum(f) == 2*q-7
    return tuple(q-1-z for z in f)

def make_test(q):
    full = (1 << q)-1
    def rot(s,k):
        k %= q
        return ((s << k) & full) | (s >> (q-k))
    @lru_cache(maxsize=50000)
    def dilate(s,d,w):
        # Union of rotations by 0,d,...,wd, by doubling.
        n = 1
        while 2*n <= w+1:
            s |= rot(s,n*d)
            n *= 2
        return s | rot(s,(w+1-n)*d)
    def test(c,d,h):
        # h = alpha_0+alpha_1+alpha_2-alpha_3-alpha_4-alpha_5.
        def possible(t,x):
            off = t*h
            steps = []
            for i,v in enumerate(x):
                l,u = max(0,v-c[2*i]), min(v,c[2*i+1])
                if l > u:
                    return False
                off += l*d[i]
                w = min(u-l,q//gcd(q,d[i])-1)
                if w:
                    steps.append((w,d[i]))
            s = 1
            for w,di in sorted(steps,reverse=True):
                s = dilate(s,di,w)
                if s == full:
                    return True
            return bool((s >> (-off % q)) & 1)
        for i in range(6):
            if possible(0,tuple(0 if i==j else q for j in range(6))):
                return 0
        for t in sorted(range(1,q),key=lambda t:(-gcd(q,t),t)):
            base = (t,)*3+(q-t,)*3
            for i,j in pairs:
                x = list(base)
                x[i] += q
                x[j] += q
                if possible(t,x):
                    return t
        return None
    return test

for q in (8,16,32,64):
    test = make_test(q)
    stats = Counter()
    deepest = -1
    ex = None
    for k in range(18000):
        c = capacities(q,k%3)
        m = k%7
        if m==0:
            d = [rng.randrange(1,q) for _ in range(6)]
        elif m==1:
            d = [1 << rng.randrange(q.bit_length()-1) for _ in range(6)]
        elif m in (2,3,4):
            d = [rng.choice((q//2,0) if m==4 else (q//2,)) for _ in range(6)]
            for j in rng.sample(range(6),m-1):
                d[j] = rng.randrange(1,q,2)
        else:
            d = [0]*6
            for j in rng.sample(range(6),m-4):
                d[j] = rng.randrange(1,q)
        h = rng.randrange(q)
        t = test(c,d,h)
        order = q//gcd(t,q) if t is not None else q+1
        stats[order] += 1
        if order > deepest:
            deepest,ex = order,(c,tuple(d),h,t)
        if t is None:
            break
    print("q",q,"first successful t by additive order",sorted(stats.items()),
          "hardest (interleaved capacities, deltas, h, t)",ex,flush=True)
```
