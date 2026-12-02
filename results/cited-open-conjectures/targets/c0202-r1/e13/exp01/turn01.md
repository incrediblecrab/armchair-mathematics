```python
from collections import Counter
from itertools import product

def gray(r):
    return r ^ (r >> 1)

def rank(x):
    s = 1
    while s < x.bit_length():
        x ^= x >> s
        s *= 2
    return x

def rotations(x, n):
    m = (1 << n) - 1
    return [((x << j) & m) | (x >> (n-j)) for j in range(n)]

def T(r, n):
    # Forbid every cyclic factor witnessing a first disagreement below r.
    # States are lengths of longest suffixes matching proper threshold prefixes.
    if r == 1 << n:
        return 0
    x = gray(r)
    go, fail = [], [0]
    for q in range(n):
        bit = (x >> (n-1-q)) & 1
        rb = (r >> (n-1-q)) & 1
        f = go[fail[q]] if q else (0, 0)
        row = [-1, -1]
        if not rb:
            row[1-bit] = f[1-bit]
        if f[bit] >= 0:
            row[bit] = q+1 if q+1 < n else f[bit]
        go.append(row)
        if row[bit] != q+1:
            break
        fail.append(f[bit])

    # D_i(z)=det(I-z A_i), A_i the leading i-state transition matrix.
    # Its superdiagonal is 1, so each backward edge subtracts one shifted D_j.
    ds = [[1]]
    for q, row in enumerate(go):
        d = ds[-1] + [0]
        for j in row:
            if 0 <= j <= q:
                s = q+1-j
                for h, v in enumerate(ds[j]):
                    d[s+h] -= v
        ds.append(d)
    d = ds[-1]
    terms = [(i, v) for i, v in enumerate(d) if i and v]
    # -z D'/D gives traces. Each surviving cyclic labeled word has exactly
    # one initial state, determined by its preceding n symbols.
    tr = [0]
    for h in range(1, n+1):
        v = -h*d[h] if h < len(d) else 0
        for i, c in terms:
            if i >= h:
                break
            v -= c * tr[h-i]
        tr.append(v)
    return tr[n]

for n in range(1, 9):
    hist = Counter(min(map(rank, rotations(x,n))) for x in range(1 << n))
    s = 0
    for r in range((1 << n)-1, -1, -1):
        s += hist[r]
        assert T(r,n) == s, (r,n,T(r,n),s)
print("T validated at every threshold for n=1..8", flush=True)

def roots(d):
    # Only primitive odd-weight roots, in their minimum-rank orientation.
    for u in range(1, 1 << (d-1), 2):
        if not u.bit_count() & 1:
            continue
        rr = [rank(x) for x in rotations(u,d)]
        if rr[0] < min(rr[1:]):
            yield u

def inspect(u,d,k):
    n = d*k
    mask = (1 << n)-1
    b = u * (mask // ((1 << d)-1))
    B = rank(b)
    L, period, pos = 0, 1, 0
    for pos1 in range(2*d, 0, -1):
        if not B & (1 << (n-pos1)):
            continue
        t = B ^ ((1 << (n-pos1+1))-1)
        if not t:
            continue
        w = gray(t)
        rr = [rank(y) for y in rotations(w,n)]
        if t == min(rr):
            L, period, pos = t, len(set(rr)), pos1
            break
    tb = T(B,n)
    mass = T(L,n) - period - tb
    assert mass >= 0
    if mass:
        # Last r<B with T(r)>T(B) is the true predecessor rank.
        lo, hi = L+1, B
        while hi-lo > 1:
            mid = (lo+hi)//2
            if T(mid,n) > tb:
                lo = mid
            else:
                hi = mid
        a = gray(lo)
        ar, br = rotations(a,n), rotations(b,n)
        p = len(set(ar))
        assert lo == min(map(rank,ar)) and B == min(map(rank,br))
        assert T(lo,n)-tb == p
        print("HIT", dict(d=d,k=k,U=format(u,f"0{d}b"),L=L,
              a=format(a,f"0{n}b"),b=format(b,f"0{n}b"),ranks=(lo,B),
              rotation_minima=(min(map(rank,ar)),min(map(rank,br))),
              period=p, predecessor_root=format(a,f"0{n}b")[:p],
              T_values=(T(lo,n),tb),T_difference=p,
              distances=[(a^v).bit_count() for v in br]), flush=True)
        return None
    return pos, B-L, L, B, tb, period

widest = None
total = 0
for d in range(8,15):
    us = list(roots(d))
    for k in (3,5,7):
        if k*d < 40:
            continue
        hist = Counter()
        for u in us:
            result = inspect(u,d,k)
            if result is None:
                raise SystemExit
            pos, gap, L, B, tb, period = result
            hist[pos] += 1
            total += 1
            if widest is None or gap > widest[0]:
                widest = (gap,d,k,format(u,f"0{d}b"),L,B,tb+period,tb,period,pos)
        print("d,k,roots,flip-position-histogram",d,k,len(us),sorted(hist.items()),flush=True)
print("total",total,"widest (gap,d,k,U,L,B,T(L),T(B),period,flip)",widest)
```
