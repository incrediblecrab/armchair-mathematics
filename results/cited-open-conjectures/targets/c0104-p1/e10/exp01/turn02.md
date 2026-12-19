```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from time import monotonic

# Certify whole infinite chambers of J and H, not just individual column lists.
# A bin p means j_(p-1) <= h < j_p (no lower bound when p=0).
def verify_chamber(r, bins, mult):
    t = len(bins)
    s = sum(mult)
    d = 4-s
    D = comb(r, 2)
    events = []
    for i in range(r):
        events.extend(('h', a) for a, p in enumerate(bins) if p == i)
        events.append(('j', i))
    coord = {}
    base = 0
    for v, ev in enumerate(events):
        if v:
            # Only J followed by a mark may tie.
            base += int((events[v-1][0], ev[0]) != ('j', 'h'))
        coord[ev] = (base, v)
    def distance(right, left):
        b, q = coord[right]
        a, p = coord[left]
        return b-a, tuple(1 << (4*j) for j in range(p, q))
    # Packed monomial exponents; no exponent can exceed D+s <= 10.
    def add(out, src, c=1):
        if c:
            for m, n in src.items():
                out[m] = out.get(m, 0) + c*n
    def linear(out, src, c, terms):
        add(out, src, c)
        for u in terms:
            for m, n in src.items():
                z = m+u
                out[z] = out.get(z, 0) + n
    def inc(k, i, q=1):
        return k[:i] + (k[i]+q,) + k[i+1:]
    pairs = [(i,l,*distance(('j',l), ('j',i))) for l in range(r) for i in range(l)]
    @cache
    def vand(k):
        v = [{0:comb(D,l)} if l <= D else {} for l in range(d+1)]
        for i,l,c,g in pairs:
            u = k[l]-k[i]
            w = [{} for _ in v]
            for e in range(d+1):
                linear(w[e], v[e], c+u, g)
                if e:
                    add(w[e], v[e-1], -u)
            v = w
        return v
    @cache
    def endpoint(k):
        # Twice the spectral weight avoids halves in the q=2 correction.
        v = vand(k)
        out = {}
        add(out, v[d], 2)
        if s and d >= 2:
            K = sum(k)
            add(out, v[d-2], -2*K)
            if d == 3:
                add(out, v[0], -K)
            for i, n in enumerate(k):
                if n:
                    w = vand(inc(k,i))
                    add(out, w[d-2], 2*n)
                    if d == 3:
                        add(out, w[0], 2*n)
                        add(out, vand(inc(k,i,2))[0], -n)
        return {m:n for m,n in out.items() if n}
    marks = [a for a in reversed(range(t)) for _ in range(mult[a])]
    dist = {(a,i):distance(('j',i),('h',a)) for a,p in enumerate(bins) for i in range(p,r)}
    @cache
    def rec(pos, k, lo):
        if pos == s:
            return endpoint(k)
        a = marks[pos]
        again = pos+1 < s and marks[pos+1] == a
        out = {}
        for i in range(max(lo,bins[a]), r):
            nxt = i+1 if again else 0
            c, terms = dist[a,i]
            linear(out, rec(pos+1,inc(k,i),nxt), c+k[i], terms)
            if k[i]:
                add(out, rec(pos+1,k,nxt), -k[i])
        return {m:n for m,n in out.items() if n}
    p = rec(0,(0,)*r,0)
    assert all(n % 2 == 0 for n in p.values())
    bad = [(m,n//2) for m,n in p.items() if n < 0]
    return len(p), min(bad, key=lambda a:a[1]) if bad else None, tuple(events)

def compositions(n,t):
    if t == 0:
        if n == 0:
            yield ()
        return
    for m in range(1,n-t+2):
        for rest in compositions(n-m,t-1):
            yield (m,)+rest

start = monotonic()
for r in (1,2,3,4):
    for s in range(5):
        counts = Counter()
        first = None
        complete = True
        for t in range(s+1):
            for mult in compositions(s,t):
                for bins in combinations_with_replacement(range(r),t):
                    if any(m > r-p for m,p in zip(mult,bins)):
                        continue
                    size, bad, events = verify_chamber(r,bins,mult)
                    counts["chambers"] += 1
                    counts["nonzero coordinates"] += size
                    counts["zero polynomials"] += size == 0
                    if bad:
                        counts["bad chambers"] += 1
                        if first is None:
                            m,c = bad
                            first = (bins,mult,events,tuple((m>>(4*i))&15 for i in range(r+t-1)),c)
                    if monotonic()-start > 235:
                        complete = False
                        break
                if not complete: break
            if not complete: break
        print("r,s",r,s,"complete",complete,dict(counts),"first negative gap coordinate",first,flush=True)
        if not complete:
            break
    if not complete:
        break
```
