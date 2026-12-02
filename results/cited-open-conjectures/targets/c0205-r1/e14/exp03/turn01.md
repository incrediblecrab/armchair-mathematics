```python
from itertools import combinations_with_replacement
from functools import lru_cache
from collections import Counter
import hashlib

# A path is an alternating word: 0=row, 1=column; add 2 to mark a gateway.
paths = []
for n in range(1, 15):
    for start in range(2 if n % 2 else 1):
        paths.append(tuple((start+i) % 2 for i in range(n)))
shapes = [s for s in combinations_with_replacement(paths, 3)
          if sum(map(len, s)) == 16 and sum(p.count(0) for p in s) == 8]
def marked(s):
    sites = [(i,j) for i,p in enumerate(s) for j in range(len(p))]
    out = set()
    for i,j in sites:
        if s[i][j] != 0:
            continue
        for a,b in sites:
            if s[a][b] != 1 or (i == a and abs(j-b) == 1):
                continue
            t = [list(p) for p in s]
            t[i][j] += 2
            t[a][b] += 2
            out.add(tuple(sorted(min(tuple(p),tuple(p[::-1])) for p in t)))
    return sorted(out)

pc = int.bit_count
@lru_cache(None)
def margins(inside, outside, p):
    # Can the inside rows be confined to p low columns? Giving those
    # columns the largest margins maximizes every bipartite flow cut.
    b = (4,4,4,4,4,3,3)
    for u in range(len(inside)+1):
        for v in range(len(outside)+1):
            bound = sum(min(x,u+v) for x in b[:p]) + sum(min(x,v) for x in b[p:])
            if sum(inside[:u])+sum(outside[:v]) > bound:
                return False
    return True

def analyze(s):
    num = [0,0]
    E, components = [], []
    g = [None,None]
    for path in s:
        vs = []
        for x in path:
            side = x % 2
            if x >= 2:
                g[side] = num[side]
            vs.append(num[side])
            num[side] += 1
        comp = []
        for j in range(len(path)-1):
            edge = tuple(vs[j:j+2])
            comp.append(len(E))
            E.append(edge if path[j]%2 == 0 else edge[::-1])
        components.append(comp)
    assert num == [8,8] and len(E) == 13 and tuple(g) not in E
    opts = [set() for e in E]
    for side in range(2):
        es = [e if not side else e[::-1] for e in E]
        B = [0]*8
        for r,c in es + [(g[side],g[1-side])]:
            B[r] |= 1<<c
        deg = [5-pc(m) for m in B]
        union = [0]*256
        for a in range(1,256):
            i = a & -a
            union[a] = union[a^i] | B[i.bit_length()-1]
        for a in range(1,256):
            n = pc(a)
            if n < 3:
                continue
            h = union[a]
            p = n+3-pc(h)
            if not (n-((a>>g[side])&1) <= p <= 7):
                continue
            if 9-pc(h) < 3:
                continue
            ins = tuple(sorted((deg[i] for i in range(8) if a>>i&1),reverse=True))
            outs = tuple(sorted((deg[i] for i in range(8) if not a>>i&1),reverse=True))
            if not margins(ins,outs,p):
                continue
            # Every nonempty subset of a also has to expand by three.
            t = (a-1)&a
            while t and pc(union[t])+p >= pc(t)+3:
                t = (t-1)&a
            if t:
                continue
            for j,(r,c) in enumerate(es):
                if a>>r&1 and not (union[a^(1<<r)]>>c&1):
                    b = (255^h) | (1<<c)
                    # (high rows in L, high columns in R, total size of L)
                    opts[j].add((a,b,n) if not side else (b,a,13-n))
    individually = sum(bool(o) for o in opts)
    if individually != 13:
        return individually, False, 0
    def compatible(j,o,k,v):
        samehead = E[j][1] == E[k][1]
        side = 0 if samehead else 1
        assert samehead or E[j][0] == E[k][0]
        if o[side] & v[side]:
            return False
        total = o[2]+v[2] if samehead else 26-o[2]-v[2]
        # Of the 5 neighbors in the augmented matrix, only the two
        # critical endpoints may be in the union of the two fragments.
        return total <= 12 and total-pc(o[side]|v[side]) <= 7
    ways = 1
    for comp in components:
        if not comp:
            continue
        d = {o:1 for o in opts[comp[0]]}
        for j,k in zip(comp,comp[1:]):
            d = {v:sum(w for o,w in d.items() if compatible(j,o,k,v)) for v in opts[k]}
            d = {v:w for v,w in d.items() if w}
        ways *= sum(d.values())
    return individually, bool(ways), ways

hist = Counter()
survivors = []
totalways = 0
records = hashlib.sha256()
for s in shapes:
    for m in marked(s):
        count, ok, ways = analyze(m)
        hist[count] += 1
        records.update((repr((m,count,ways))+'\n').encode())
        if ok:
            survivors.append((m,ways))
            totalways += ways
print("unmarked colored shapes:",len(shapes),"marked orbits:",sum(hist.values()))
print("number of individually supported heavy edges (necessary filter):",sorted(hist.items()))
print("orbits surviving shared-endpoint path DP:",len(survivors),"projected assignments:",totalways)
print("records SHA256:",records.hexdigest())
print("first surviving marked paths and assignment counts:",survivors[:8])
```
