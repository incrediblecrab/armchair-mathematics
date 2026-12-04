```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import networkx as nx

# Every connected component with at most five edges has at most six vertices,
# so the NetworkX atlas contains every possible connected component of J.
components = []
for H in nx.graph_atlas_g():
    h, q = len(H), H.number_of_edges()
    if not (1 <= h <= 6 and q <= 5 and nx.is_connected(H)):
        continue
    if any(all(H.has_edge(a, b) for a, b in zip(p, p[1:]))
           for p in permutations(H, 5)):
        continue
    components.append((h, tuple(H.edges())))

def cores(start=0, used=0, edges=()):
    if used == 8:
        yield edges
        return
    for i in range(start, len(components)):
        h, es = components[i]
        if used+h <= 8 and len(edges)+len(es) <= 5:
            yield from cores(i, used+h, edges+tuple((used+a, used+b) for a,b in es))

# In B use labels 0,...,s-1 for Z and s,s+1 for c,d.
templates = []
for s in range(4, 9):
    for a in range(s+1):
        for d in range(s-a+1):
            both = s-a-d
            for cd in (0, 1):
                es = tuple([(z,s) for z in range(s) if z<a or z>=a+d]
                           + [(z,s+1) for z in range(s) if z>=a]
                           + ([(s,s+1)] if cd else []))
                b = len(es)
                if not 6 <= b <= 8:
                    continue
                covers = [p for p in combinations(range(s+2), 2)
                          if all(i in p or j in p for i,j in es)]
                if covers == [(s,s+1)]:
                    assert a+both > 0 and d+both > 0
                    templates.append((s, es, b, a+both+cd, d+both+cd))

def make_F(J, assignment, template):
    s, es, *_ = template
    F = [0]*(s+11)
    def add(i,j):
        F[i] |= 1<<j
        F[j] |= 1<<i
    core_edges = {tuple(sorted(e)) for e in J}
    for i,j in combinations(range(9), 2):  # x=8
        if (i,j) not in core_edges:
            add(i,j)
    for i,j in es:
        add(9+i,9+j)
    for v,t in enumerate(assignment):
        if t & 1: add(v,9+s)
        if t & 2: add(v,10+s)
    return F

# Independent full omission/house test; returns a reconstructible witness.
def omission_witness(F, edge=None):
    f = F.copy()
    n = len(f)
    if edge is not None:
        i,j = edge
        assert f[i] & (1<<j)
        f[i] ^= 1<<j
        f[j] ^= 1<<i
    eligible = [v for v in range(n) if edge is None or v not in edge]
    for R in combinations(eligible, 6):
        U = ((1<<n)-1) ^ sum(1<<v for v in R)
        support = [v for v in range(n) if U & (1<<v) and f[v] & U]
        if len(support) > 5:
            continue
        isolates = [v for v in range(n) if U & (1<<v) and not (f[v] & U)]
        five = support + isolates[:5-len(support)]
        for p in permutations(five):
            if all(not (f[i] & (1<<j)) for i,j in zip(p,p[1:])):
                return R,p
    return None

core_stats = defaultdict(list)
by_m = defaultdict(Counter)
by_bad = defaultdict(Counter)
examples = {}
full_tests = hits = 0

for J in cores():
    q = len(J)
    adj = [set() for _ in range(8)]
    for i,j in J:
        adj[i].add(j)
        adj[j].add(i)
    deg = [len(t) for t in adj]

    # Test the missing A-pairs xv first. If v uses all its cross allowance,
    # x and v each have F-degree seven AFTER deleting xv. Six omissions
    # cannot isolate either. All s centers must then be in B (x forbids
    # every other A-vertex), and the unique two-cover forces the centers Z.
    # Neither c nor d can be retained since each has an F-neighbor in Z.
    # Thus the only possible omissions are c,d and four of A-{x,v}.
    # For each of the 35 choices, the retained five must have a host path
    # x-v-i-j-k, since x has just one host neighbor on those five.
    short = []
    for v in range(8):
        other = set(range(8))-{v}
        good_omissions = 0
        for triple in combinations(sorted(other),3):
            good_omissions += any(i in adj[v] and j in adj[i] and k in adj[j]
                                  for i,j,k in permutations(triple))
        if not good_omissions:
            short.append(v)
    core_stats[q].append(len(short))

    # Group only for counting. Every assignment on the fixed representative
    # J is included; c and d are ordered. No orbit-size assumptions.
    opts = [tuple(t for t in range(4) if t.bit_count() <= dv) for dv in deg]
    groups = Counter()
    rep = {}
    exceptional = defaultdict(list)
    for ts in product(*opts):
        tc = sum(t & 1 for t in ts)
        td = sum(t >> 1 for t in ts)
        if tc+td < q+3:  # necessary since b<=8 and m>=47
            continue
        bad = sum(ts[v].bit_count() == deg[v] for v in short)
        key = tc,td,bad
        groups[key] += 1
        rep.setdefault(key,ts)
        if not bad:
            exceptional[key].append(ts)

    for T in templates:
        s,es,b,dc,dd = T
        for key,count in groups.items():
            tc,td,bad = key
            m = 36-q+b+tc+td
            if m < 47 or tc+dc > 8 or td+dd > 8:
                continue
            by_m[s][m] += count
            by_bad[s][bad] += count
            if bad:
                if s not in examples or bad < examples[s][0]:
                    ts = rep[key]
                    v = next(v for v in short if ts[v].bit_count() == deg[v])
                    examples[s] = bad,make_F(J,ts,T),(8,v),m
                continue
            for ts in exceptional[key]:
                F = make_F(J,ts,T)
                full_tests += 1
                if omission_witness(F) is not None:
                    continue
                repairs = {}
                for i,j in combinations(range(len(F)),2):
                    if F[i] & (1<<j):
                        w = omission_witness(F,(i,j))
                        if w is None:
                            break
                        repairs[i,j] = w
                else:
                    hits += 1
                    print("HIT: s, F adjacency bitmasks, repair table:",s,F,repairs)

print("q: (# unlabeled cores, min and max number of xv not repaired by Z)")
for q,values in sorted(core_stats.items()):
    print(q, (len(values), min(values), max(values)))
for s in range(4,9):
    print("s",s,"B templates",sum(T[0]==s for T in templates),
          "configurations",sum(by_m[s].values()),
          "by m",dict(sorted(by_m[s].items())),
          "by number of certified failed xv",dict(sorted(by_bad[s].items())))
    if s in examples:
        bad,F,e,m = examples[s]
        assert max(t.bit_count() for t in F)==8 and sum(t.bit_count() for t in F)==2*m
        assert omission_witness(F,e) is None
        print("  unrestricted six-omission cross-check passed for",e,"at m",m)
print("passed root-pair screen:",full_tests,"saturated improvements:",hits)
```
