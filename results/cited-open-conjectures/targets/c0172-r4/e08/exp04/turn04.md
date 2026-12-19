```python
from collections import deque
from functools import lru_cache
from itertools import combinations
from time import monotonic
import numpy as np

# Close the two constant-height cases, which have no short->tall anchor.
# Reflection sends tall diagonal 1 to 0 and preserves face indices:
# hub face, outside face with two x's, outside face with two y's.
def experiment(h, deadline):
    B = 4**(1+h)
    W = B*B
    fresh = sum(1 << j for j in range(W) if j % 4 not in (1,2))
    def faces(d):
        return [(0,1,3)] + ([] if not h else
               ([(1,3,4),(1,4,2)] if d == 0 else [(1,3,2),(2,3,4)]))
    sectors = [(d,m) for d in range(1+h) for m in range(1 << (1+2*h))]
    pop = np.array([s.bit_count() for s in range(16)])
    i,j,k = np.ogrid[:B,:B,:B]
    col = [0,i%4,i//4,j%4,j//4,k%4,k//4]

    @lru_cache(None)
    def tables(e,r):
        d,m = e
        g,n = r
        lf = faces(d)
        rf = [tuple(v+2 if v else 0 for v in f) for f in faces(g)]
        lm = [f for u,f in enumerate(lf) if m>>u & 1]
        rm = [f for u,f in enumerate(rf) if n>>u & 1]
        good = np.ones((B,B,B),dtype=bool)
        for f in rm:
            for a,b in combinations(f,2):
                good &= col[a] != col[b]
        for v in range(3,4+h):
            if any(v in f for f in lm+rm):
                continue
            nbr = set().union(*(set(f)-{v} for f in lf+rf if v in f))
            seen = 0
            for u in nbr:
                seen = seen | (1 << col[u])
            good &= pop[seen] >= min(3,len(nbr))
        bits = good.astype(np.int64) @ (1 << np.arange(B))
        row = [int(bits[i,j]) << (j*B) for i in range(B) for j in range(B)]
        chunks = []
        for start in range(0,W,8):
            lut = [0]
            for b in row[start:start+8]:
                lut += [x|b for x in lut]
            chunks.append(lut)
        return chunks

    @lru_cache(120000)
    def image(e,r,z):
        if not z:
            return 0
        q = 0
        for b,t in zip(z.to_bytes((z.bit_length()+7)//8,"little"),tables(e,r)):
            if b:
                q |= t[b]
        return q

    def rank(m):
        return (m & 1,m.bit_count(),m)

    def run(m, ypairs, seconds):
        a = (0,m)
        alphabet = [r for r in sectors if rank(r[1]) <= rank(m)]
        hub = bool(m & 1)
        orig = tuple(1 << ((1+4*yl)*B+2+4*yr) for yl,yr in ypairs)
        # With no hub mark anywhere, track the walks that have also seen
        # an x outside {1,2}. Otherwise all walks qualify at the hub.
        init = orig if hub else tuple(z for u in orig for z in (u,0))
        def step(e,r,p):
            if hub:
                return tuple(image(e,r,z) for z in p)
            out = []
            for t in range(0,len(p),2):
                q = image(e,r,p[t])
                out.extend((q,(q & fresh) | image(e,r,p[t+1])))
            return tuple(out)
        def closes(e,p):
            q = step(e,a,p)
            return any(z & u for u,z in zip(orig,q if hub else q[1::2]))
        def le(p,q):
            return all(x & y == x for x,y in zip(p,q))
        D = {r:{} for r in alphabet}
        queue = deque()
        def put(r,p,path):
            dest = D[r]
            if p in dest or any(le(t,p) for t in dest):
                return None
            if not closes(r,p):
                return path
            for t in [t for t in dest if le(p,t)]:
                del dest[t]
            dest[p] = path
            queue.append((r,p))
            return None
        checks = 0
        for e in alphabet:
            q = step(a,e,init)
            for r in alphabet:
                fail = put(r,step(e,r,q),(a,e,r))
                if fail:
                    return "restricted failure",fail
        until = min(deadline,monotonic()+seconds)
        while queue and monotonic() < until:
            e,p = queue.popleft()
            if p not in D[e]:
                continue
            path = D[e][p]
            for r in alphabet:
                checks += 1
                fail = put(r,step(e,r,p),path+(r,))
                if fail:
                    return "restricted failure", fail
        if queue:
            return "time cap",(sum(map(len,D.values())),checks)
        # Audit initial coverage and inductiveness against the FINAL basis.
        def covered(r,p):
            return p in D[r] or any(le(t,p) for t in D[r])
        assert all(covered(r,step(e,r,step(a,e,init))) for e in alphabet for r in alphabet)
        assert all(closes(e,p) and all(covered(r,step(e,r,p)) for r in alphabet)
                   for e in alphabet for p in D[e])
        return "all lengths",(len(alphabet),sum(map(len,D.values())),checks)

    for m in sorted(set(m for _,m in sectors),key=rank):
        if monotonic() >= deadline:
            break
        options = [((0,0),)] if not h else [
            ((0,3),), ((0,3),(3,0)), ((0,3),(3,0),(2,3),(2,0))]
        for pairs in options:
            status,data = run(m,pairs,22)
            print("height",h,"maximal mask",m,"anchor y pairs",pairs,status,data,flush=True)
            if status != "restricted failure" or monotonic() >= deadline:
                break
    tables.cache_clear()
    image.cache_clear()

deadline = monotonic()+255
experiment(0,deadline)
experiment(1,deadline)
```
