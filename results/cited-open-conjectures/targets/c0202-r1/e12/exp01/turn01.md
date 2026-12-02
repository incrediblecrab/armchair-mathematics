```python
from bisect import bisect_left
from collections import Counter
from time import monotonic

def gray(r):
    return r ^ (r >> 1)

def rank(w):
    v = w
    while w:
        w >>= 1
        v ^= w
    return v

def rotations(w, n):
    mask = (1 << n) - 1
    return [((w << i) & mask) | (w >> (n-i)) for i in range(n)]

def extreme(n, r, sign):
    # Return (2k, 2^i + sign, i), or None if no iterate rejects r.
    N = 1 << n
    t, d = r + (r & 1), N - 1 + 2*(r & 1)
    y = t
    best = None
    for i in range(1, n):
        m = 1 << i
        y <<= 1
        if y > d:
            y = 2*d - y
        if y < t:
            h = ((r >> (n-i)) + 1) & ~1
            v = m - sign
            if best is None or sign*(h*best[1] - best[0]*v) > 0:
                best = (h, v, i)
                delta = sign*(h*d - t*v)
                assert delta > 0
                bound = 2*t*v
        # Any later interval containing x has its far endpoint less
        # than 2*x/(2^(i+1)-sign) away from x.
        if best is not None and (2*m-sign)*delta >= bound:
            break
    return best

def outside(n, h, v, sign):
    N = 1 << n
    f = (N*h)//v
    if f >= N:
        return N if sign > 0 else N-1
    cmp = (f + (f & 1))*v - h*(N - 1 + 2*(f & 1))
    return f + sign if sign*cmp < 0 else f

def seek(n, r, sign, lo, hi, cap, cover=None):
    steps = 0
    while lo <= r <= hi:
        b = extreme(n, r, sign)
        if b is None:
            return r, steps
        if steps == cap:
            return -2, steps
        h, v, i = b
        s = outside(n, h, v, sign)
        assert sign*(s-r) > 0
        if cover is not None:
            cover.append((r, s, i, h//2))
        r = s
        steps += 1
    return -1, steps

def certificate(n, p, j, a, b):
    C = j << (n-p)
    x, y = gray(a), gray(b)
    rx, ry = rotations(x,n), rotations(y,n)
    per = next(i for i in range(1,n+1) if rx[i % n] == x)
    left, right = [], []
    assert seek(n,C-1,-1,a,C-1,1<<60,left)[0] == a
    assert seek(n,C,1,C,b,1<<60,right)[0] == b
    assert min(map(rank,rx)) == a and min(map(rank,ry)) == b
    print("MISMATCH", dict(n=n,p=p,j=j,C=C,a=a,b=b,
          words=[format(w,f"0{n}b") for w in (x,y)],
          period=per,root_weight=(x >> (n-per)).bit_count(),
          distances=[(x^w).bit_count() for w in ry],
          cover_encoding="(start_rank,next_rank,i,k); interval (2k/(2^i+1),2k/(2^i-1))",
          left=left,right=right), flush=True)

def scan(n, depth, cap, oracle=None):
    N = 1 << n
    stats = Counter()
    deepest = None
    difficult = []
    for p in range(1, min(n,depth)+1):
        H = 1 << (n-p)
        for j in range(1,1 << p,2):
            C = j*H
            lo, hi = max(1,C-H), min(N//2-1,C+H-1)
            stats["cuts"] += 1
            if not lo < C <= hi:
                stats["empty"] += 1
                continue
            a, sa = seek(n,C-1,-1,lo,C-1,cap)
            if oracle is not None:
                z = bisect_left(oracle,C)
                expected = oracle[z-1] if z and oracle[z-1] >= lo else -1
                assert a == expected, (n,p,j,a,expected)
            if a == -1:
                stats["empty"] += 1
                continue
            b, sb = seek(n,C,1,C,hi,cap)
            if oracle is not None:
                expected = oracle[z] if z < len(oracle) and oracle[z] <= hi else -1
                assert b == expected, (n,p,j,b,expected)
            if b == -1:
                stats["empty"] += 1
                continue
            if -2 in (a,b):
                stats["capped"] += 1
                if len(difficult) < 12:
                    difficult.append((p,j,a == -2,b == -2))
                continue
            stats["occupied"] += 1
            if a%2 == 0 and b%2 == 1:
                stats["target"] += 1
                if a+b != 2*C-1:
                    stats["mismatch"] += 1
                    certificate(n,p,j,a,b)
                assert (a+b == 2*C-1) == ((gray(a)^gray(b)).bit_count() == 1)
                item = (b-a,p,j,a,b,sa,sb)
                if deepest is None or item > deepest:
                    deepest = item
    return dict(stats), deepest, difficult

start = monotonic()
small = Counter()
for n in range(1,13):
    N = 1 << n
    accepted = []
    for r in range(N):
        direct = min(map(rank,rotations(gray(r),n))) == r
        for sign in (-1,1):
            result = extreme(n,r,sign)
            assert (result is None) == direct, (n,r,sign)
            # Independently enumerate every covering interval; ties are OK.
            t, d = r + (r&1), N-1+2*(r&1)
            for i in range(1,n):
                m = 1 << i
                h = 2*((m*t+d)//(2*d))
                if (m-1)*t < h*d < (m+1)*t:
                    assert sign*(result[0]*(m-sign)-h*result[1]) >= 0
        if direct and gray(r) not in (0,N-1):
            accepted.append(r)
    counts, _, _ = scan(n,n,N,accepted)
    assert counts.get("occupied",0) == max(0,len(accepted)-1)
    small.update(counts)
print("direct n=1..12:", dict(small), "rank points",sum(1<<n for n in range(1,13)),flush=True)

for n in (40,41,64,127,128):
    print("pilot",n,scan(n,14,32),"elapsed",round(monotonic()-start,2),flush=True)
```
