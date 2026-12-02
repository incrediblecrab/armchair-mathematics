```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic

# Exhaust a branch of the proposed descent rather than sample more terminals.
# In T, keep the cliques C,D of size five and only the bridge 10-15
# between them. X=A+B and Y=C+D are still completely joined.
start = monotonic()
V = range(20)
ALL = (1 << 20) - 1
X = (1 << 10) - 1
Y = ALL ^ X
a, c = 1, 11
special = (0, 5, 10, 15)
E = list(combinations(V, 2))
seed = {(u,v) for u,v in E
        if not (u < 5 <= v < 10) or (u,v) == (0,5)}
dual = {e for e in seed if not (10 <= e[0] < 15 <= e[1]) or e == (10,15)}
refined = dual - {(o+1,o+i) for o in special for i in (2,3)}

def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def rows(graph):
    adj = [0]*20
    for u,v in graph:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)

# Independently count P on all ten-sets for the two branch roots.
def counts(graph):
    from array import array
    adj = rows(graph)
    p = array('H', [0]) * (1<<20)
    p[0] = 1
    hist = Counter()
    for s in range(1,1<<20):
        n = s.bit_count()
        if n>10 or n%2:
            continue
        b = s & -s
        r = s ^ b
        p[s] = sum(p[r ^ (1<<w)] for w in vertices(adj[b.bit_length()-1] & r))
        if n==10:
            hist[p[s]] += 1
    return min(hist),sum(hist.values()),p[X],p[Y]

for name,graph in [('double bridge',dual),('double unique matching',refined)]:
    result = counts(graph)
    print(name, "edges, (minimum P10, ten-sets, P(X), P(Y)):",
          len(graph),result,flush=True)
    assert result[0]>0 and result[1]==184756

# Branch-wide obstruction: in the refined branch a,c already have degree
# 12. Their edges into the opposite half must all survive. They have no
# common nonneighbor, so in any tight Tutte partition for a-c there can
# be no third odd part: U must be empty. Every other vertex in a's part
# must be a nonneighbor of c and conversely. Exhaust the two odd parts.
adjR = rows(refined)
assert adjR[a].bit_count()==adjR[c].bit_count()==12
Na = ALL & ~((1<<a)|adjR[a])
Nc = ALL & ~((1<<c)|adjR[c])
assert Na & ~X == Nc & ~Y == 0
hist = Counter()
for i in range(0,9,2):
    for L in combinations(vertices(Nc),i):
        for R in combinations(vertices(Na),8-i):
            groups = ((a,)+L,(c,)+R)
            cross = [(u,v) for u in groups[0] for v in groups[1]
                     if (u,v)!=(a,c) and adjR[u] & (1<<v)]
            loss = Counter(z for e in cross for z in e)
            deficit = max((12+loss[v]-adjR[v].bit_count() for v in V))
            hist[i,deficit] += 1
assert hist and all(deficit>0 for i,deficit in hist)
print("refined branch, all possible two-part barriers for 1-11:",
      "counts by (size of first part minus 1, excess over degree budget):",
      sorted(hist.items()),flush=True)
print("refined branch excluded: 1-11 must remain, but cannot be forced.",flush=True)

# Broader test: do not prescribe ANY deletions after the double bridge.
# For an ordinary cross edge a-c enumerate ALL potential tight Tutte
# barriers, modulo permutations of ordinary vertices within each clique
# fixing a and c. If it is forced in a descendant, some barrier consists
# of s+2 odd parts on 10-s vertices. The endpoints occupy distinct parts;
# any even components can be absorbed into an odd part. All seed edges
# between parts except a-c must have been deleted. Those required
# deletions alone give the unique maximal graph realizing that cut.
adj = rows(dual)
slack = [r.bit_count()-12 for r in adj]
fixed = [0]*20
for u,v in ((0,5),(10,15),(a,c)):
    fixed[u] |= 1<<v
    fixed[v] |= 1<<u
pools = []
for o in special:
    pools.append(1<<o)
    pools.append(sum(1<<v for v in range(o+1,o+5) if v not in (a,c)))
pools = tuple(pools)
available = ALL ^ (1<<a) ^ (1<<c)

@lru_cache(maxsize=8192)
def choices(avail,n):
    if not n:
        return ((0,0),)
    opts = [(0,0,0)]
    for j,pool in enumerate(pools):
        rest = avail & pool
        prefix = [0]
        while rest and len(prefix)<=n:
            b = rest & -rest
            prefix.append(prefix[-1] | b)
            rest ^= b
        opts = [(k+h,m|prefix[h],code|(h<<(3*j)))
                for k,m,code in opts for h in range(min(n-k,len(prefix)-1)+1)]
    return tuple((m,code) for k,m,code in opts if k==n)

shapes = set()
for s in range(5):
    for h in product(range(1,11-s,2),repeat=s+2):
        if sum(h)==10-s and h[2:]==tuple(sorted(h[2:])):
            shapes.add(h)

nodes = 0
raw = Counter()
cuts = {}
def visit(j,avail,occupied,groups,lastcode):
    global nodes
    if j==len(shape):
        raw[shape] += 1
        deleted = tuple(sorted((u,v) for g in groups for u in vertices(g)
                               for v in vertices(adj[u] & (occupied ^ g))
                               if u<v and (u,v)!=(a,c)))
        if deleted not in cuts:
            cuts[deleted] = (shape,groups)
        return
    for add,code in choices(avail,shape[j]-int(j<2)):
        if j>=3 and shape[j]==shape[j-1] and code<lastcode:
            continue
        nodes += 1
        if not (nodes & 16383) and monotonic()-start>160:
            raise TimeoutError
        new = groups[:j]+(groups[j]|add,)+groups[j+1:]
        occ = occupied|add
        ok = True
        for g in new:
            other = occ ^ g
            for u in vertices(g):
                d = adj[u] & other
                if u==a:
                    d &= ~(1<<c)
                elif u==c:
                    d &= ~(1<<a)
                if d & fixed[u] or d.bit_count()>slack[u]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            visit(j+1,avail^add,occ,new,code)

complete = True
try:
    for shape in sorted(shapes):
        visit(0,available,(1<<a)|(1<<c),
              (1<<a,1<<c)+(0,)*(len(shape)-2),-1)
except TimeoutError:
    complete = False
print("unrefined ordinary cross edge: cut enumeration complete, nodes, "
      "feasible orbit representatives, distinct labeled deletion masks:",
      complete,nodes,sum(raw.values()),len(cuts),flush=True)

# Exact positivity test on each maximal graph; bit S records whether
# S is the union of disjoint matching edges. Check each prefix early.
clear = []
for i in V:
    z = (1 << (1<<i))-1
    for j in range(i+1,20):
        z |= z << (1<<j)
    clear.append(z)
layer = [1]+[0]*10
ten = []
for j in V:
    for h in range(min(10,j+1),0,-1):
        layer[h] |= layer[h-1] << (1<<j)
    ten.append(layer[10])
def allgood(rr):
    f = 1
    for j in V:
        h = 0
        for i in vertices(rr[j] & ((1<<j)-1)):
            h |= (f & clear[i]) << (1<<i)
        f |= h << (1<<j)
        if ten[j] & ~f:
            return False
    return True

profiles = Counter()
valid_shapes = Counter()
tested = 0
example = None
for deleted,(shape,groups) in sorted(cuts.items(),key=lambda z:len(z[0])):
    if monotonic()-start>235:
        break
    rr = list(adj)
    for u,v in deleted:
        rr[u] ^= 1<<v
        rr[v] ^= 1<<u
    tested += 1
    if not allgood(rr):
        continue
    valid_shapes[shape] += 1
    da = ((adj[a]^rr[a]) & Y).bit_count()
    dc = ((adj[c]^rr[c]) & X).bit_count()
    ds = max((adj[v]^rr[v]).bit_count() for v in special)
    profiles[da,dc,ds] += 1
    if example is None:
        occupied = sum(groups)
        s = len(groups)-2
        residual = occupied | sum(1<<v for v in list(vertices(ALL^occupied))[:s])
        example = (deleted,residual)
print("maximal graphs checked, viable, exhaustive:",
      tested,sum(profiles.values()),complete and tested==len(cuts))
print("viable count by (required cross deletions at a, at c, "
      "maximum required deletions at a bridge endpoint):",sorted(profiles.items()))
print("viable shapes:",sorted(valid_shapes.items()))
if example:
    deleted,residual = example
    gp = dual-set(deleted)
    @lru_cache(None)
    def pm(s):
        if not s:
            return 1
        b=s&-s
        r=s^b
        return sum(pm(r^(1<<w)) for w in vertices(checkrows[b.bit_length()-1]&r))
    checkrows = rows(gp)
    r = residual
    cert = (pm(r),pm(r^(1<<a)^(1<<c)),pm(ALL^r))
    assert cert[0]==cert[1]>0 and cert[2]>0
    print("smallest viable witness found (deletions from double bridge, R, "
          "P(R), P(R-a-c), P(complement)):",deleted,list(vertices(r)),*cert)
```
