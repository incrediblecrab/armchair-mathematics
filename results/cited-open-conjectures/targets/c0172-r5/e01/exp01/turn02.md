```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import product
from time import monotonic

# Try to certify all words with a smaller witness automaton. Rows discarded
# here can cause false rejections, never false acceptances. In both runs,
# require every prefix to satisfy the original open-neighborhood test.
def canon(c):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in c)

rows, ids = {}, {}
for w in (4, 5, 6):
    rows[w] = sorted({canon(c) for c in product(range(4), repeat=w)})
    ids[w] = {r:i for i,r in enumerate(rows[w])}

def bits(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b ^= t

def orbit_perms(w):
    return [tuple((s+j*d)%w for j in range(w))
            for s in range(w) for d in (1,-1)]

@lru_cache(None)
def orientations(w, ears):
    imgs = []
    for p in orbit_perms(w):
        e = sum(1<<j for j in range(w) if ears >> p[j] & 1)
        imgs.append((e,p))
    m = min(e for e,p in imgs)
    return m, [p for e,p in imgs if e == m]

@lru_cache(None)
def permvec(w,p):
    return tuple(1 << ids[w][canon(r[j] for j in p)] for r in rows[w])

@lru_cache(120000)
def images(w,ears,tab):
    m, pp = orientations(w,ears)
    ii = tuple(bits(tab))
    return m, tuple(sorted({sum(permvec(w,p)[i] for i in ii) for p in pp}))

@lru_cache(None)
def moves(w,ears):
    out = []
    for s in range(w):
        p = tuple((s+j)%w for j in range(w))
        for k in range(2,w+1):
            v = w+3-k
            if not 4 <= v <= 6:
                continue
            e = int(k==2) | sum(1<<(2+j) for j,x in enumerate(p[k:]) if ears >> x & 1)
            out.append((s,k,v,e,p))
    return out

@lru_cache(None)
def transfer(w,ears,s,k,proper):
    p = tuple((s+j)%w for j in range(w))
    v = w+3-k
    dest = []
    for r in rows[w]:
        arc = tuple(r[i] for i in p[:k])
        if len(set(arc)) < min(k,3):
            dest.append(0)
            continue
        forbid = {arc[0],arc[-1]} if proper else set()
        for i in p[:k]:
            if ears >> i & 1:
                # The ear has exactly its two boundary neighbors. Their
                # colors differ by prefix validity; it now needs a third.
                forbid.update((r[(i-1)%w],r[(i+1)%w]))
        b = 0
        for c in range(4):
            if c in forbid:
                continue
            q = canon((c, arc[-1], *(r[i] for i in p[k:]), arc[0]))
            b |= 1 << ids[v][q]
        dest.append(b)
    return tuple(dest)

def experiment(proper,limit):
    start = monotonic()
    init = sum(1<<ids[4][r] for r in ((0,1,0,1),(0,1,0,2),(0,1,2,1)))
    # Each entry is one whole table of independently attainable rows, not
    # a union across words. For identical ear geometry a subset is harder.
    hard = defaultdict(set)
    q = deque()
    def insert(w,e,b,path):
        ce,orb = images(w,e,b)
        key = orb[0]
        bucket = hard[w,ce]
        if key in bucket:
            return False
        for x in bucket:
            if any(x & y == x for y in orb):
                return False
        obsolete = [x for x in bucket if any(x & y == y for y in orb)]
        bucket.difference_update(obsolete)
        bucket.add(key)
        q.append((w,e,b,ce,key,path))
        return True
    insert(4,0,init,())
    expanded = edges = 0
    last = -1
    best = (3,())
    while q:
        w,e,b,ce,key,path = q.popleft()
        if key not in hard[w,ce]:
            continue
        if len(path) != last:
            last = len(path)
            print("proper-boundary",proper,"depth",last,"expanded",expanded,
                  "antichain",sum(map(len,hard.values())),"queue",len(q),
                  "smallest nonempty table",best[0],flush=True)
        if monotonic()-start > limit:
            print("TIME LIMIT", "expanded",expanded,"transitions",edges,"best",best,flush=True)
            return False
        ii = tuple(bits(b))
        expanded += 1
        for s,k,v,ne,p in moves(w,e):
            dest = transfer(w,e,s,k,proper)
            nb = 0
            for i in ii:
                nb |= dest[i]
            edges += 1
            if not nb:
                print("RESTRICTED rejection only; word",path+((s,k),),
                      "predecessor ears",e,"rows",[rows[w][i] for i in ii],
                      "expanded",expanded,"transitions",edges,flush=True)
                return False
            if nb.bit_count() < best[0]:
                best = (nb.bit_count(),path+((s,k),))
            insert(v,ne,nb,path+((s,k),))
    print("FIXED POINT",proper,"expanded",expanded,"transitions",edges,
          "minimal whole tables by (width,ear mask)",{k:len(v) for k,v in sorted(hard.items())},
          "best",best,flush=True)
    # Independently check the final antichain itself, including all of its
    # arcs, even if a predecessor was expanded before some supersets vanished.
    checked = 0
    for (w,e),bucket in hard.items():
        for b in bucket:
            assert b
            for s,k,v,ne,p in moves(w,e):
                vec = transfer(w,e,s,k,proper)
                nb = 0
                for i in bits(b):
                    nb |= vec[i]
                ce,orb = images(v,ne,nb)
                assert any(x & y == x for x in hard[v,ce] for y in orb)
                checked += 1
    print("verified inductive transitions",checked,flush=True)
    return True

if not experiment(True,85):
    experiment(False,175)
```
