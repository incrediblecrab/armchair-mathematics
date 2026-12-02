```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter

D = [226,2145,4184,8276,39,27,43,7171,26116,22660,25348,20632,2480,1864,10048]
X, Y = (1 << 7)-1, ((1 << 8)-1) << 7
V = X | Y
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def covers(offset, size):
    vs = range(offset, offset+size)
    return [tuple(1 << v for v in p) for p in permutations(vs)
            if all(D[u] >> v & 1 for u,v in zip(vs,p))]
cx, cy = covers(0,7), covers(7,8)
nx, ny = len(cx), len(cy)
print("cycle covers, graphs:", nx, ny, nx*ny*24, flush=True)

def parts(offset, size, cvs):
    block = ((1 << size)-1) << offset
    result = [[] for _ in range(3)]
    for s in range(3):
        for st in combinations(bits(block),s):
            free = block ^ sum(1 << i for i in st)
            l = free
            while True:
                r = free ^ l
                req = [(i-offset, D[i] & r) for i in bits(l) if D[i] & r]
                if all(m.bit_count() == 1 for _,m in req):
                    ok = sum(1 << j for j,c in enumerate(cvs)
                             if all(c[i] == m for i,m in req))
                    if ok:
                        result[s].append((l,r,ok))
                if not l: break
                l = (l-1) & free
    return result
px, py = parts(0,7,cx), parts(7,8,cy)
tails = [i for i in bits(X) if D[i] & Y]
heads = [next(bits(D[i] & Y)) for i in tails]
heavy = [(i,j) for i in bits(Y) for j in bits(D[i] & X)]
assert len(heavy) == 12 and len(set(heads)) == len(tails) == 4
H = [0]*15
for i,j in heavy: H[i] |= 1 << j
ps = list(permutations(heads))
@lru_cache(None)
def rect(a,b):
    return sum(b << (i*ny) for i in bits(a))
allpairs = (1 << (nx*ny))-1
# crossing index 0 means no heavy arc, indices 1..12 name the unique arc.
bad = [[0]*13 for _ in ps]
for sx in range(3):
    for sy in range(3-sx):
        for lx,rx,ax in px[sx]:
            for ly,ry,ay in py[sy]:
                if not (lx|ly) or not (rx|ry): continue
                cross = [(u,v) for u in bits(ly) for v in bits(H[u]&rx)]
                if len(cross)>1: continue
                e = 1+heavy.index(cross[0]) if cross else 0
                mask = rect(ax,ay)
                for t,p in enumerate(ps):
                    if not any((lx>>u & 1) and (ry>>v & 1) for u,v in zip(tails,p)):
                        bad[t][e] |= mask

hist = Counter()
best = -1
for t,b in enumerate(bad):
    strong = allpairs ^ b[0]
    scores = [strong]+[0]*12
    for marks in b[1:]:
        for c in range(12,0,-1):
            scores[c] = (scores[c]&~marks) | (scores[c-1]&marks)
        scores[0] &= ~marks
    for c,m in enumerate(scores):
        hist[c] += m.bit_count()
        if m and c > best:
            best = c
            ix,iy = divmod(next(bits(m)),ny)
            rows = [(D[i]&X)^cx[ix][i] for i in bits(X)] + [D[i]^cy[iy][i-7] for i in bits(Y)]
            for u,v in zip(tails,ps[t]): rows[u] |= 1 << v
print("strong graphs by critical-heavy count:", sorted((c,n) for c,n in hist.items() if n))
if best >= 0:
    def reachable(rows, start, allowed):
        seen = 1 << start
        front = seen
        while front:
            u = next(bits(front))
            front ^= 1 << u
            add = rows[u] & allowed & ~seen
            front |= add
            seen |= add
        return seen
    dels = [s for q in range(3) for s in combinations(range(15),q)]
    rev = [sum(1 << u for u in range(15) if rows[u]>>v&1) for v in range(15)]
    for s in dels:
        free = V ^ sum(1 << i for i in s)
        root = next(bits(free))
        assert reachable(rows,root,free) == reachable(rev,root,free) == free
    crit = {}
    for u,v in heavy:
        dr = rows.copy()
        dr[u] ^= 1 << v
        for s in combinations(set(range(15))-{u,v},2):
            free = V ^ sum(1 << i for i in s)
            if not (reachable(dr,u,free)>>v&1):
                crit[u,v] = s
                break
    assert len(crit)==best and all((rows[i].bit_count()==3) != (rev[i].bit_count()==3) for i in range(15))
    print("best masks:",rows,"deletions:",len(dels),"separators:",crit)

def equiv_patterns():
    a = [(0,)]
    for _ in range(3):
        a = [s+(v,) for s in a for v in range(max(s)+2)]
    def canon(s):
        vals = list(dict.fromkeys(s))
        return tuple(vals.index(v) for v in s)
    kinds = set()
    for a1 in a:
        for a2 in a:
            if len(set(zip(a1,a2)))<4: continue
            if not any(len({a1[i] for i in inds})==len({a2[i] for i in inds})==3
                       for inds in combinations(range(4),3)): continue
            kinds.add(min((canon([a1[i] for i in p]),canon([a2[i] for i in p]))
                          for p in permutations(range(4))))
    return sorted(kinds)
print("interface orbits (tail labels, head labels):",equiv_patterns())
```
