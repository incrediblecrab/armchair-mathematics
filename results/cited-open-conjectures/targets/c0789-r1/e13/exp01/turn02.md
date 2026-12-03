```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic

V = range(16)
E = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(E)}
def ei(a,b):
    return idx[min(a,b), max(a,b)]
def bits(m):
    while m:
        q = m & -m
        yield q.bit_length()-1
        m ^= q
def perm(j,b):
    return (0,) + tuple(1+5*((0,2,1)[l] if j%2 else l)+(2**j*i+b)%5
                        for l in range(3) for i in range(5))
G = [perm(j,b) for j in range(4) for b in range(5)]
T = [[1 << ei(g[x],g[y]) for x,y in E] for g in G]
def image(m,t):
    return sum(t[i] for i in bits(m))
short = [int(x,16) for x in ('442080001102820210401080420',
                             '442080002090105008801080420')]
old = [tuple(image(m,t) for t in T[:5]) for m in short]
assert all(set(o)=={image(m,t) for t in T} for m,o in zip(short,old))

# Gauge-fix the pencil: + at the smaller endpoint and - at the larger.
# Signing a factor against every pencil block is then exactly orienting
# each cycle consistently. Reversing a cycle toggles all its flag bits.
@lru_cache(maxsize=2048)
def orientation(m):
    adj = [[] for _ in V]
    for e in bits(m):
        a,b = E[e]
        adj[a].append(b)
        adj[b].append(a)
    assert all(len(s)==2 for s in adj)
    out = {}
    seen = set()
    k = 0
    for v in V:
        if v in seen:
            continue
        a,b = v, min(adj[v])
        while a not in seen:
            seen.add(a)
            out[ei(a,b)] = (k, int(a>b))
            a,b = b, next(c for c in adj[b] if c!=a)
        assert a==v
        k += 1
    return k,out

def signable(rows):
    flags = []
    off = 1
    for m in rows:
        k,d = orientation(m)
        flags.append({e:(1<<(off+c))|s for e,(c,s) in d.items()})
        off += k
    piv = {}
    for i,j in combinations(range(len(rows)),2):
        a,b = bits(rows[i]&rows[j])
        eq = 1 ^ flags[i][a] ^ flags[i][b] ^ flags[j][a] ^ flags[j][b]
        while eq>1:
            h = eq.bit_length()
            if h not in piv:
                piv[h] = eq
                break
            eq ^= piv[h]
        if eq==1:
            return False
    return True
assert all(signable(o) for o in old)

# Each of these four neighbor pairs has stabilizer <h^2>. At one
# representative of every h^2-vertex orbit, list all possible two-edge
# stars, closing each star under h^2. Join them on their common edges.
neg = G[10]
assert all(neg[neg[v]]==v for v in V)
stars = [sum(1<<ei(v,w) for w in V if w!=v) for v in V]
reps = sorted((v for v in V if v<=neg[v]),key=lambda v:(neg[v]!=v,v))
def join_tables(path):
    used = 0
    tables = []
    for v in reps:
        scope = stars[v] | stars[neg[v]]
        overlap = scope & used
        options = set()
        for x,y in ([path] if v==0 else combinations((w for w in V if w!=v),2)):
            m = (1<<ei(v,x)) | (1<<ei(v,y))
            m |= image(m,T[10])
            if (m&stars[v]).bit_count()==2:
                options.add(m)
        table = defaultdict(list)
        for m in sorted(options):
            table[m&overlap].append(m & ~used)
        tables.append((overlap,table))
        used |= scope
    assert used==(1<<120)-1
    return tables

def extensions(path):
    assert set(neg[v] for v in path)==set(path)
    trans, seen = [], set()
    for g,t in zip(G,T):
        target = tuple(sorted(g[v] for v in path))
        if target not in seen:
            seen.add(target)
            trans.append(t)
    assert len(trans)==10
    tables = join_tables(path)
    counts = [Counter() for _ in short]
    survivors = [[] for _ in short]
    for z,o in enumerate(old):
        def visit(i,m):
            if i==len(tables):
                if not all((m&a).bit_count()==2 for a in o):
                    return
                counts[z]['old intersections'] += 1
                orb = [m]
                for t in trans[1:]:
                    n = image(m,t)
                    if (m&n).bit_count()!=2:
                        return
                    orb.append(n)
                counts[z]['all intersections'] += 1
                assert all((a&b).bit_count()==2 for a,b in combinations(o+tuple(orb),2))
                if signable(o+tuple(orb)):
                    survivors[z].append(m)
                    counts[z]['signed'] += 1
                return
            overlap,table = tables[i]
            for add in table.get(m&overlap,()):
                n = m|add
                if all((n&a).bit_count()<=2 for a in o):
                    visit(i+1,n)
        visit(0,0)
    print("path",path,"counts by short seed:",[dict(c) for c in counts],
          "first signed masks:",[[hex(m) for m in s[:8]] for s in survivors],flush=True)
    return survivors

start = monotonic()
results = {}
for path in [(1,6),(2,5),(7,10),(8,9)]:
    results[path] = extensions(path)
    print("elapsed seconds",round(monotonic()-start,2),flush=True)
    if not any(all(results[p][z] for p in results) for z in range(2)):
        print("No short seed can extend through all tested mandatory orbits.")
        break
```
