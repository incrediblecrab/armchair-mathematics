```python
from collections import Counter
from hashlib import sha256

def gray(r):
    return r ^ (r >> 1)

def rank(x, n):
    k = 1
    while k < n:
        x ^= x >> k
        k <<= 1
    return x

def possible(n, p, v):
    edges = [[], []]
    back = {}
    fail = prev = 0
    for q in range(p):
        bit = (v >> (p-1-q)) & 1
        c = bit ^ prev
        prev = bit
        f = edges[c][fail] if q else 0
        if f < 0:
            return False
        other = -1 if bit else (edges[1-c][fail] if q else 0)
        edges[c].append(q+1)
        edges[1-c].append(other)
        if other >= 0:
            back[other] = back.get(other, 0) | (1 << q)
        fail = f
    goal = 1 << p
    for c in (0, 1):
        d = edges[c][fail]
        if d >= 0:
            back[d] = back.get(d, 0) | goal
    links = [(1 << d, mask) for d, mask in back.items()]
    B = goal
    for _ in range(n):
        U = B >> 1
        for bit, mask in links:
            if B & bit:
                U |= mask
        if U == B:
            break
        B = U
    return bool(B & goal)

def prefix_end(n, p, v, s):
    if not possible(n, p, v):
        return -1
    while p < n:
        p += 1
        v = (v << 1) | int(s < 0)
        if not possible(n, p, v):
            v ^= 1
    return v

def endpoint(n, N, p, v, s, lo, hi):
    r = hi if s < 0 else lo
    for _ in range(128):
        t = r + (r & 1)
        d = N-1 + 2*(r & 1)
        y = t
        best = None
        for i in range(1, n):
            m = 1 << i
            y <<= 1
            if y > d:
                y = 2*d-y
            if y < t:
                h = ((r >> (n-i))+1) & ~1
                den = m-s
                if best is None or s*(h*best[1]-best[0]*den) > 0:
                    best = h, den
                    delta = s*(h*d-t*den)
                    bound = 2*t*den
            if best and (2*m-s)*delta >= bound:
                break
        if best is None:
            return r
        h, den = best
        f = N*h//den
        if f >= N:
            r = N if s > 0 else N-1
        else:
            cmp = (f+(f&1))*den - h*(N-1+2*(f&1))
            r = f+s if s*cmp < 0 else f
        if not lo <= r <= hi:
            return -1
    u = prefix_end(n, p, v, s)
    return u if lo <= u <= hi else -1

def period(x, n):
    xx = (x << n) | x
    mask = (1 << n)-1
    return next(i for i in range(1, n+1) if ((xx >> i) & mask) == x)

def labeled_count_ge(n, r):
    # Independent gap certificate: trace(A^n) counts labeled cyclic words
    # whose every length-n rotation has prefix-parity rank at least r.
    w, t = format(gray(r), f"0{n}b"), format(r, f"0{n}b")
    forbidden = tuple(w[:i] + ("1" if w[i]=="0" else "0")
                      for i in range(n) if t[i]=="1")
    prefixes = {w[:i] for i in range(n)}
    adj = []
    for i in range(n):
        dest = []
        for c in "01":
            z = w[:i] + c
            if z.endswith(forbidden):
                continue
            while z not in prefixes:
                z = z[1:]
            dest.append(len(z))
        adj.append(dest)
    total = 0
    for q in range(n):
        v = [0]*n
        v[q] = 1
        for _ in range(n):
            u = [0]*n
            for count, dest in zip(v, adj):
                if count:
                    for k in dest:
                        u[k] += count
            v = u
        total += v[q]
    return total

# Check the counting certificate against the definitions at small lengths.
for n in range(1, 8):
    N = 1 << n
    minima = [min(rank((((x << n)|x) >> i) & (N-1), n) for i in range(n))
              for x in range(N)]
    for r in range(N):
        assert labeled_count_ge(n, r) == sum(m >= r for m in minima)

digest = sha256()
hist = Counter()
comparisons = 0
largest = ()
for n in range(40, 129):
    N = 1 << n
    mask = N-1
    for p in range(1, 15):
        H = N >> p
        for j in range(1, 1 << p, 2):
            C = j*H
            lo, hi = max(1, C-H), min(N//2-1, C+H-1)
            if not lo < C <= hi:
                continue
            a = endpoint(n, N, p, j-1, -1, lo, C-1)
            if a < 0:
                continue
            b = endpoint(n, N, p, j, 1, C, hi)
            if b < 0:
                continue
            digest.update(f"{n},{p},{j},{a},{b}\n".encode())
            x, y = gray(a), gray(b)
            yy = (y << n) | y
            distances = [(x ^ ((yy >> i) & mask)).bit_count() for i in range(n)]
            comparisons += n
            display, graph = distances[0], min(distances)
            assert (display == 1) == (a+b == 2*C-1)
            hist[display,graph] += 1
            if display != 1:
                d = period(x, n)
                assert d < n and (x >> (n-d)).bit_count() % 2 == 1
                assert display == graph == n//d == abs(x.bit_count()-y.bit_count())
            if not a&1 and b&1:
                assert display == 1
                largest = max(largest, (b-a,n,p,j,a,b))

assert digest.hexdigest() == "51646f20543b99e3d2bd12c7631e75f14d5dd7cf7e062d6a9141955d3e266c5c"
print("all relative distances:",comparisons,"histogram (display,min):",sorted(hist.items()))
span,n,p,j,a,b = largest
x,y = gray(a),gray(b)
def minimum(x):
    return min(rank((((x << n)|x) >> i) & ((1 << n)-1), n) for i in range(n))
ca,cb = labeled_count_ge(n,a),labeled_count_ge(n,b)
assert minimum(x) == a and minimum(y) == b and ca-cb == period(x,n)
print("largest target:",dict(n=n,p=p,j=j,a=a,b=b,span=span,
      flipped_position_MSB_1=n-(x^y).bit_length()+1,
      predecessor_period=period(x,n),root_weight=(x >> (n-period(x,n))).bit_count(),
      labeled_minrank_ge_a=ca,labeled_minrank_ge_b=cb,difference=ca-cb))
```
