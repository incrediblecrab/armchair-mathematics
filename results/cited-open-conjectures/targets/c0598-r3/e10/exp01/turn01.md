```python
from itertools import product
from collections import Counter

# A restricted-game survivor U must, for EVERY stationary cross-pair a,b,
# contain a hole in U - (N[a] | N[b]). Otherwise the roamer walks into the
# robber's remaining component and wins there (connected chordal => cop-win).
# In a P6-free graph the hole has length 4, 5, or 6.
#
# Start with the largest roots: choose one distinct private representative
# per anchor, so there are exactly 24-2*d exceptional outside vertices.
# No same-side edge is presumed absent.
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def local(D, A, B, cap, H, extra):
    """Necessary P6 and degree tests on anchor incidences of a proposed hole."""
    n = len(H)
    forced = [0]*D
    for i, step in product(range(n), (-1, 1)):
        used = H[i]
        others = 0
        for length in range(2, n):  # up to n-1 consecutive hole vertices: induced
            nxt = H[(i+(length-1)*step) % n]
            used |= nxt
            others |= nxt
            if length < 3:
                continue
            for a in bits(H[i] & ~others):
                same, opp = (A,B) if (1<<a)&A else (B,A)
                if length >= 5:
                    return False  # a followed by five hole vertices
                if opp & ~used:
                    if length == 4:
                        return False  # opposite anchor, a, then four hole vertices
                    # With three hole vertices, append a, a missing opposite
                    # anchor, then s. The only possible chord is a--s.
                    for s in bits(same & ~used):
                        forced[a] |= 1<<s
                        forced[s] |= 1<<a
    return all((B if (1<<a)&A else A).bit_count() + 1
               + ((extra>>a)&1) + forced[a].bit_count() <= cap
               for a in range(D))

def profiles(d, p, q, cap, exceptional):
    A = (1<<p)-1
    B = ((1<<q)-1)<<p
    count = Counter()
    first = {}
    for n in (4,5,6):
        for sides in product(range(2),repeat=n-exceptional):
            na = sides.count(0)
            nb = len(sides)-na
            if na>p or nb>q:
                continue
            avail = [iter(range(p)),iter(range(p,d))]
            priv = [1<<next(avail[s]) for s in sides]
            def masks():
                if not exceptional:
                    yield 0
                    return
                # One exceptional vertex on this hole. In the hard d=11
                # case the two exceptions cannot be covered by one cross-pair:
                # they have disjoint, nonempty neighborhoods on the SAME side.
                # Enumerate its mask up to permutations of unused anchors.
                for side, start, used, size in [(0,0,na,p),(1,p,nb,q)]:
                    for seen in range(1<<used):
                        for fresh in range(size-used+1):
                            m = (seen | (((1<<fresh)-1)<<used))<<start
                            if m and m.bit_count()<size:
                                yield m
            for m in masks():
                H = ([m] if exceptional else []) + priv
                if local(d,A,B,cap,H,m):
                    count[n] += 1
                    first.setdefault(n,(H,m))
    return tuple(count[n] for n in (4,5,6)), first

for cap in (7,8,9):
    for d in (12,11,10):
        for p in range(2,d//2+1):
            q=d-p
            if max(p,q)+1>cap:
                continue
            c,f=profiles(d,p,q,cap,0)
            if d==11:
                e,g=profiles(d,p,q,cap,1)
            else:
                e,g=None,{}
            print("cap,sides",cap,(p,q),"private hole profiles",c,
                  "one hard exception",e,
                  "first exceptional C4",g.get(4))
```
