```python
from functools import lru_cache
from math import gcd
from time import monotonic

def search(n):
    N = n*n
    full = (1 << N) - 1
    row = full // ((1 << n) - 1)
    keep = [row*((1 << (n-x))-1) for x in range(n)]
    neg = [(-i % n) + n*(-(i//n) % n) for i in range(N)]
    half = [i for i in range(1, N) if i < neg[i]]
    halfmask = sum(1 << i for i in half)
    divisors = [d for d in range(1, n+1) if n % d == 0]

    def shift(b, x, y):
        x %= n
        k = n*(y % n)
        b = ((b & keep[x]) << x) | ((b & (full ^ keep[x])) >> (n-x))
        return ((b << k) & full) | (b >> (N-k))

    @lru_cache(None)
    def intervals(L, v):
        vx, vy = v % n, v//n
        masks = []
        for s in range(-L, L+1):
            K, J = L+s, L*(L-1)//2
            F = (K-1)**2//4
            lo = F-J-(L//2)*s
            hi = (L-1)*K-F-J-(L//2)*s
            m = 0
            for t in range(lo, min(hi+1, lo+n)):
                m |= 1 << ((t*vx % n) + n*(t*vy % n))
            masks.append((s, m))
        return masks

    def progression(L, c, v, seen):
        cx, cy, vx, vy = c % n, c//n, v % n, v//n
        pts = tuple((cx+j*vx) % n + n*((cy+j*vy) % n)
                    for j in range(-(L//2), L//2+1))
        u = 0
        for i in pts:
            u |= (1 << i) | (1 << neg[i])
        if u.bit_count() != 2*L or u in seen:
            return
        seen.add(u)
        sums = [0, 0]
        for s, m in intervals(L, v):
            sums[s % 2] |= shift(m, s*cx, s*cy)
        if not sums[1] & 1:
            return (c, v, pts, u, *sums)

    @lru_cache(None)
    def catalog(L, first):
        if first and L > 1:
            # GL_2 sends the step to (d,0). Unit scaling of y and
            # shearing x by y then give these center representatives.
            choices = ((x+n*(b % n), d) for d in divisors if n//d >= L
                       for b in divisors for x in range(b))
        elif first:
            choices = ((d, 0) for d in divisors if d < n)
        else:
            vs = [0] if L == 1 else [
                v for v in half if n//gcd(n, v % n, v//n) >= L]
            choices = ((c, v) for v in vs for c in half)
        seen = set()
        return [p for c, v in choices if (p := progression(L, c, v, seen))]

    def compatible(p, q):
        return not ((p[3] & q[3]) or (p[4] & q[5]) or (p[5] & q[4]))

    def join(p, q):
        e, o = p[4:]
        for i in q[2]:
            x, y = i % n, i//n
            e, o = (e | shift(o,x,y) | shift(o,-x,-y),
                    o | shift(e,x,y) | shift(e,-x,-y))
        return e, o

    def verify(triple):
        pos = [i for p in triple for i in p[2]]
        A = pos + [neg[i] for i in pos[1:]]
        assert len(set(A)) == 2*n-1
        # Independent literal subset recurrence, with ordinary coordinate tuples.
        D = [set() for _ in range(n+1)]
        D[0].add((0,0))
        for j, i in enumerate(A, 1):
            for k in range(min(n,j), 0, -1):
                D[k].update(((x+i % n) % n, (y+i//n) % n) for x,y in D[k-1])
        assert (0,0) not in D[n]
        print("COUNTEREXAMPLE", n, "A =", [divmod(i,n)[::-1] for i in A],
              "size of Sigma_n =", len(D[n]), "contains origin = False", flush=True)

    stats = [0]*4
    parts = [(a,b,n-a-b) for a in range(1,n,2) for b in range(1,a+1,2)
             if 1 <= n-a-b <= b]
    for a,b,h in parts:
        for p in catalog(a, True):
            stats[0] += 1
            by_center = {}
            for r in catalog(h, False):
                if compatible(p, r):
                    by_center.setdefault(min(r[0],neg[r[0]]), []).append(r)
            if not by_center:
                continue
            for q in catalog(b, False):
                if not compatible(p, q):
                    continue
                stats[1] += 1
                e, o = join(p, q)
                assert not o & 1
                free = full ^ (e | p[3] | q[3])
                if free.bit_count() < 2*h:
                    continue
                stats[2] += 1
                centers = free & halfmask
                while centers:
                    bit = centers & -centers
                    centers ^= bit
                    for r in by_center.get(bit.bit_length()-1, ()):
                        if r[3] & ~free:
                            continue
                        stats[3] += 1
                        if not ((e & r[5]) or (o & r[4])):
                            verify((p,q,r))
                            return True
    print("exhausted n =", n, "length partitions =", len(parts),
          "normalized firsts / compatible prefixes visited / prefixes with enough free pairs / final interval checks =",
          *stats, "counterexamples = 0", flush=True)
    return False

start = monotonic()
for n in (3,5,7,9,11,13,15):
    if search(n):
        break
print("seconds", round(monotonic()-start, 2))
```
