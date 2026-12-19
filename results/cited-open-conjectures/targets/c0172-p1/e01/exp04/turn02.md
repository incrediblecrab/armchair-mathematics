```python
from collections import deque
from functools import lru_cache
from itertools import product
from time import monotonic

# All hub faces are marked. An inserted cap vertex gets the third
# non-hub color missing from its two inner corners.
states = list(product(range(3), range(4), range(16)))
idx = {s:i for i,s in enumerate(states)}
def transition(d, mark):
    rows = []
    for x,o,m in states:
        r = 0
        for y in range(3 if d == 'H' else 4):
            if d == 'H' and x == y:
                continue
            if mark and len({x,o,y}) < 3:
                continue
            for z in ((1,2,4,8) if mark else (0,)):
                if d == 'H':
                    t = (y,o,m | (1<<x) | (1<<y) | z)
                else:
                    if (m | (1<<x) | (1<<y) | z).bit_count() < 3:
                        continue
                    t = (x,y,(1<<x) | (1<<o) | z)
                r |= 1 << idx[t]
        rows.append(r)
    return rows

T = {d+str(b): transition(d,b) for d in 'HV' for b in (0,1)}
@lru_cache(maxsize=150000)
def advance(r, a):
    out, table = 0, T[a]
    while r:
        bit = r & -r
        out |= table[bit.bit_length()-1]
        r ^= bit
    return out

# One seam representative per orbit under permutations fixing the hub.
# The current inner color occurs in the mask after either kind of step.
def swap(c):
    return (0,2,1,3)[c]
def swapped(m):
    return sum(1<<swap(c) for c in range(4) if (m>>c)&1)
starts = [idx[0,o,m] for o in range(4) for m in range(1,16,2)
          if (o,m) <= (swap(o),swapped(m))]
I = tuple(1<<s for s in starts)
def pack(rows):
    return int.from_bytes(b''.join(r.to_bytes(24,'little') for r in rows),'little')
def positive(rows):
    return any(a & b for a,b in zip(rows,I))

def search(label, q0, nextq, accept, seconds):
    # At a given syntax state, discard a relation only if a reachable
    # subset exists: any suffix killing the superset kills the subset.
    fifo = deque()
    minimal = {}
    def push(q,rows,w):
        k = pack(rows)
        bucket = minimal.setdefault(q,set())
        if any((v & k) == v for v in bucket):
            return
        bucket.difference_update([v for v in bucket if (v & k) == k])
        bucket.add(k)
        fifo.append((q,rows,k,w))
    push(q0,I,'')
    t = monotonic()
    expanded = checked = maxlen = 0
    while fifo:
        q,rows,k,w = fifo.popleft()
        if k not in minimal[q]:
            continue
        if accept(q):
            checked += 1
            if not positive(rows):
                print(label, "ZERO TRACE:",w,flush=True)
                return
        expanded += 1
        maxlen = max(maxlen,len(w))
        if expanded % 128 == 0 and monotonic()-t > seconds:
            print(label,"CUTOFF","expanded",expanded,"queue",len(fifo),
                  "max length processed",maxlen,"accepting checked",checked,flush=True)
            return
        for d,qq in nextq(q):
            for b in (0,1):
                a = d+str(b)
                push(qq,tuple(advance(r,a) for r in rows),
                     w+(d if b else d.lower()))
    print(label,"EXHAUSTED; no zero trace","expanded",expanded,
          "retained",sum(map(len,minimal.values())),"max length",maxlen,
          "accepting checked",checked,flush=True)

# Long sector repeated k times, then one short, with independent
# annulus marks at every letter, not merely marks repeated by sector.
# k>=2 gives both cycle lengths >=3 in either orientation.
def fans(long,short,limit):
    def nxt(q):
        phase,k,j = q
        if phase == 'S':
            if j < len(short):
                yield short[j], ('S',k,j+1)
        else:
            d = long[j]
            yield d, (('L',min(k+1,2),0) if j+1==len(long) else ('L',k,j+1))
            if k==2 and j==0:
                yield short[0], ('S',k,1)
    search(long+'^k '+short, ('L',0,0), nxt,
           lambda q:q[0]=='S' and q[2]==len(short),limit)

fans('HVVV','HVV',45)
fans('HHHV','HHV',45)

# Every simple word annulus has a rotation starting with H, ending
# with V, and at least two H-runs; otherwise a cross edge is repeated.
def nxt(q):
    h,v,r,last = q
    yield 'H',(min(3,h+1),v,min(2,r+(last!='H')),'H')
    if h:
        yield 'V',(h,min(3,v+1),r,'V')
search("all fully capped marked H/V words", (0,0,0,''),
       nxt,lambda q:q==(3,3,2,'V'),170)
```
