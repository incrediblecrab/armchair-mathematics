```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

s, k, m = 4, 6, 10
target = 6 + 4*m + m - m//10
start = monotonic()

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def link(g, i, j):
    g[i] |= 1 << j
    g[j] |= 1 << i

def central(rows, h):
    # 0..3: core; 4: root; 5..7: parents. Row bits denote retained incidences.
    g = [0]*8
    for i, j in combinations(range(4), 2):
        link(g, i, j)
    for i, row in enumerate(rows):
        for j in bits(row):
            link(g, i, 4+j)
    for i in range(5, 8):
        link(g, 4, i)
    for t, (i, j) in enumerate(combinations(range(5, 8), 2)):
        if h >> t & 1:
            link(g, i, j)
    return g

def expand(r, masks, sizes=(2,2,2)):
    g = r[:] + [0]*sum(sizes)
    groups = [[i] for i in range(8)]
    j = 8
    for mask, a in zip(masks, sizes):
        groups.append(list(range(j, j+a)))
        for v in range(j, j+a):
            for x in bits(mask):
                link(g, v, x)
        j += a
    return g, groups

def witness(g, s, k):
    full = (1 << len(g))-1
    # In the augmented graph the endpoints of the added edge are distinguished
    # automatically. Equivalent unused twins need only one path continuation.
    twins = [sum(1 << v for v in range(len(g))
                 if not ((g[u]^g[v]) & ~((1 << u)|(1 << v))))
             for u in range(len(g))]

    @lru_cache(None)
    def clique(z):
        if not z:
            return 0
        b = z & -z
        u = b.bit_length()-1
        a = b | clique(z & g[u])
        c = clique(z ^ b)
        return a if a.bit_count() >= c.bit_count() else c

    def path(p, used, common, nxt):
        c = clique(common)
        if c.bit_count() < s:
            return None
        if len(p) == k:
            return tuple(list(bits(c))[:s]), p
        while nxt:
            b = nxt & -nxt
            u = b.bit_length()-1
            nxt &= ~twins[u]
            w = path(p+(u,), used|b, common & g[u], g[u] & ~(used|b))
            if w is not None:
                return w
        return None

    w = path((), 0, full, full)
    clique.cache_clear()
    return w

def assess(r, masks, sizes=(2,2,2)):
    g, groups = expand(r, masks, sizes)
    if witness(g, s, k) is not None:
        return "original", None, 0
    passed = 0
    for a, A in enumerate(groups):
        for b in range(a, len(groups)):
            B = groups[b]
            if a == b and len(A) < 2:
                continue
            u, v = A[0], B[int(a == b)]
            if g[u] >> v & 1:
                continue
            gg = g[:]
            link(gg, u, v)
            if witness(gg, s, k) is None:
                return "failed", (u,v), passed
            passed += 1
    return "saturated", None, passed

leaves = tuple(15 | (1 << i) for i in range(5,8))
control = assess(central((15,)*4, 0), leaves)
assert control[0] == "saturated"
print("target", target, "unperturbed control (status, failing edge, passing types)", control)
demo = central((14,13,11,7), 7)
dg, _ = expand(demo, leaves)
ds, de, dp = assess(demo, leaves)
print("D=4 B=3 demo:", sum(x.bit_count() for x in dg)//2, ds, de, dp)
if de is not None:
    link(dg, *de)
    best = next((t, witness(dg,t,k)) for t in range(s-1,-1,-1)
                if witness(dg,t,k) is not None)
    print("demo augmented graph: maximum center size for a six-vertex path and witness", best)

# Quotient the eight-vertex central graph by permutations of core and branches.
perms = []
pairs = list(combinations(range(1,4),2))
for p0 in permutations(range(1,4)):
    p = (0,)+p0
    rp = [sum(1 << p[i] for i in bits(q)) for q in range(16)]
    hp = [sum(1 << pairs.index(tuple(sorted((p[pairs[i][0]],p[pairs[i][1]]))))
              for i in bits(q)) for q in range(8)]
    perms.append((rp,hp))

stats, reasons = Counter(), Counter()
first_local = None
hit = None
finished = True

def search():
    global first_local, hit, finished
    for rows in combinations_with_replacement(range(16),4):
        transformed = [(tuple(sorted(rp[x] for x in rows)),hp) for rp,hp in perms]
        if any(rr < rows for rr,hp in transformed):
            continue
        for h in range(8):
            if monotonic()-start > 235:
                finished = False
                return
            if any(rr == rows and hp[h] < h for rr,hp in transformed):
                continue
            stats["central representatives"] += 1
            r = central(rows,h)
            er = sum(x.bit_count() for x in r)//2
            # A universal vertex reduces s=4 to the proved s=3 case.
            # In a universal-free saturated graph every leaf has degree >=5:
            # every missing pair needs a common K4, and at degree 4 all four
            # neighbors would form a clique and be adjacent to every nonneighbor.
            slack = target-1-er-6*5
            if slack < 0:
                continue
            om = [0]*256
            for z in range(1,256):
                b = z & -z
                om[z] = max(om[z^b], 1+om[z & r[b.bit_length()-1]])
            demands = []
            impossible = False
            for i,j in combinations(range(8),2):
                if r[i] >> j & 1:
                    continue
                z = r[i] & r[j]
                if om[z] < 3:
                    impossible = True
                    break
                if om[z] == 3:
                    demands.append(((1<<i)|(1<<j),z))
            if impossible:
                continue
            univ = [i for i in range(8) if r[i].bit_count()==7]
            need = (1 << (len(demands)+len(univ)))-1
            choices = [[] for _ in range(3)]
            for q in range(256):
                cost = 2*(q.bit_count()-5)
                if not 0 <= cost <= slack or om[q] < 4:
                    continue
                if any(om[q & r[x]] < 4 for x in bits(255^q)):
                    continue
                cover = sum(1<<j for j,(xy,z) in enumerate(demands)
                            if q & xy == xy and om[q & z] >= 3)
                cover |= sum(1<<(len(demands)+j) for j,x in enumerate(univ)
                             if not (q >> x & 1))
                for i in range(3):
                    if q >> (5+i) & 1:
                        choices[i].append((q,cost,cover))
            for a,ca,va in choices[0]:
                for b,cb,vb in choices[1]:
                    if ca+cb > slack or om[a&b] < 4:
                        continue
                    for c,cc,vc in choices[2]:
                        if (ca+cb+cc > slack or va|vb|vc != need
                            or min(om[a&c],om[b&c]) < 4):
                            continue
                        stats["passed all local clique and budget tests"] += 1
                        result, edge, passed = assess(r,(a,b,c))
                        stats[result] += 1
                        if result == "failed":
                            reasons[edge] += 1
                        if first_local is None:
                            first_local = (rows,h,(a,b,c),er+30+ca+cb+cc,result,edge,passed)
                        if result == "saturated":
                            hit = (rows,h,(a,b,c),er+30+ca+cb+cc)
                            return
                        if monotonic()-start > 235:
                            finished = False
                            return

search()
print("s=4, sizes=(2,2,2), exhausted:", finished and hit is None,
      "counts:", dict(stats))
print("first local survivor (rows,h,leaf masks,edges,status,failing edge,passing types):",
      first_local)
print("first failing edges:", reasons.most_common(10), "counterexample:", hit)
```
