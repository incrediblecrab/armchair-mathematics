```python
from collections import Counter
from time import monotonic
from hashlib import sha256

def gray(r):
    return r ^ (r >> 1)

def rank(w, n):
    s = 1
    while s < n:
        w ^= w >> s
        s <<= 1
    return w

def rots(w, n):
    mask = (1 << n) - 1
    return [((w << i) & mask) | (w >> (n-i)) for i in range(n)]

def possible(n, p, v):
    # Does any rotation minimum have first p rank bits v?
    # P is the Gray prefix corresponding to v. Forbid, at EVERY start,
    # each prefix of P ending in a flipped bit at which v has digit 1.
    # States are longest suffixes matching prefixes of P (lengths 0..p).
    edges = [[], []]
    back = {}
    fail = prev = 0
    for q in range(p):
        bit = (v >> (p-1-q)) & 1
        c = bit ^ prev
        prev = bit
        f = edges[c][fail] if q else 0
        if f < 0:
            return False  # P itself contains a forbidden factor
        other = -1 if bit else (edges[1-c][fail] if q else 0)
        edges[c].append(q+1)
        edges[1-c].append(other)
        if other >= 0:
            back[other] = back.get(other, 0) | (1 << q)
        fail = f
    goal = 1 << p
    for c in (0,1):
        dest = edges[c][fail]
        if dest >= 0:
            back[dest] = back.get(dest, 0) | goal
    # A closed n-walk through state p is exactly a cyclic word containing
    # P with no forbidden factor. Its minimum rotation therefore starts P.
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
    if not possible(n,p,v):
        return -1
    prefer = int(s < 0)
    while p < n:
        p += 1
        v = (v << 1) | prefer
        if not possible(n,p,v):
            v ^= 1
    return v

def farthest(n,N,r,s):
    t = r + (r&1)
    d = N-1 + 2*(r&1)
    y = t
    best = None
    for i in range(1,n):
        m = 1 << i
        y <<= 1
        if y > d:
            y = 2*d-y
        if y < t:
            h = ((r >> (n-i))+1) & ~1
            v = m-s
            if best is None or s*(h*best[1]-best[0]*v) > 0:
                best = (h,v,i)
                delta = s*(h*d-t*v)
                bound = 2*t*v
        if best and (2*m-s)*delta >= bound:
            break
    return best

def endpoint(n,N,p,prefix,s,lo,hi,stats,trace=None):
    r = hi if s < 0 else lo
    jumps = 0
    while lo <= r <= hi:
        if jumps == 128 and trace is None:
            # The interval chain can be enormous. Decide its remaining
            # extremum exactly, without assuming reflection or occupancy.
            stats["automaton_sides"] += 1
            u = prefix_end(n,p,prefix,s)
            if not lo <= u <= hi:
                return -1
            assert s*(u-r) >= 0 and min(rank(w,n) for w in rots(gray(u),n)) == u
            return u
        b = farthest(n,N,r,s)
        if b is None:
            return r
        h,v,i = b
        f = N*h//v
        if f >= N:
            nxt = N if s > 0 else N-1
        else:
            cmp = (f+(f&1))*v-h*(N-1+2*(f&1))
            nxt = f+s if s*cmp < 0 else f
        assert s*(nxt-r) > 0
        if trace is not None:
            trace.append((r,nxt,i,h//2))
        r = nxt
        jumps += 1
        stats["interval_jumps"] += 1
    return -1

def certificate(n,p,j,a,b):
    N = 1 << n
    C = j << (n-p)
    x,y = gray(a),gray(b)
    rx,ry = rots(x,n),rots(y,n)
    per = next(i for i in range(1,n+1) if rx[i%n] == x)
    assert min(rank(w,n) for w in rx) == a and min(rank(w,n) for w in ry) == b
    print("CANDIDATE",dict(n=n,p=p,j=j,C=C,a=a,b=b,
          words=[format(w,f"0{n}b") for w in (x,y)],
          period=per,root_weight=(x >> (n-per)).bit_count(),
          distances=[(x^w).bit_count() for w in ry]),flush=True)
    for s,lo,hi,expect in [(-1,a,C-1,a),(1,C,b,b)]:
        trace = []
        assert endpoint(n,N,p,j-int(s<0),s,lo,hi,Counter(),trace) == expect
        print("cover (start,next,i,k)",s,trace,flush=True)

def scan(n, digest):
    N = 1 << n
    stats = Counter()
    largest = ()
    for p in range(1,15):
        H = N >> p
        for j in range(1,1<<p,2):
            stats["cuts"] += 1
            C = j*H
            lo,hi = max(1,C-H), min(N//2-1,C+H-1)
            if not lo < C <= hi:
                continue
            a = endpoint(n,N,p,j-1,-1,lo,C-1,stats)
            if a < 0:
                continue
            b = endpoint(n,N,p,j,1,C,hi,stats)
            if b < 0:
                continue
            stats["occupied"] += 1
            digest.update(f"{n},{p},{j},{a},{b}\n".encode())
            reflected = a+b == 2*C-1
            assert reflected == ((gray(a)^gray(b)).bit_count() == 1)
            if a%2 == 0 and b%2 == 1:
                stats["target"] += 1
                if not reflected:
                    certificate(n,p,j,a,b)
                    raise RuntimeError("unpaired mismatch")
                largest = max(largest,(b-a,n,p,j,a,b))
            elif not reflected:
                w = gray(a)
                rr = rots(w,n)
                per = next(i for i in range(1,n+1) if rr[i%n] == w)
                if per == n or (w >> (n-per)).bit_count()%2 != 1:
                    certificate(n,p,j,a,b)
                    raise RuntimeError("nonexempt displayed failure outside target")
                stats["exempt_nonreflected"] += 1
    return stats,largest

start = monotonic()
checked = 0
for n in range(1,13):
    minima = {min(rank(w,n) for w in rots(x,n)) for x in range(1<<n)}
    for p in range(1,n+1):
        expected = {r >> (n-p) for r in minima}
        for v in range(1<<p):
            assert possible(n,p,v) == (v in expected), (n,p,v)
            checked += 1
print("exact cyclic prefix oracle cross-checked:",checked,"prefixes",flush=True)

total = Counter()
largest = ()
digest = sha256()
for n in range(40,129):
    st,item = scan(n,digest)
    total.update(st)
    largest = max(largest,item)
    print("n",n,"occupied,target,exempt,automaton_sides",
          *(st[k] for k in ("occupied","target","exempt_nonreflected","automaton_sides")),
          "seconds",round(monotonic()-start,1),flush=True)
    if n%10 == 0 or n == 128:
        print("through",n,dict(total),"largest",largest,"digest",digest.hexdigest(),flush=True)
```
