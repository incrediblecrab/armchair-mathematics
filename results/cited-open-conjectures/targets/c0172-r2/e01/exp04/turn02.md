```python
from itertools import product
from collections import defaultdict, Counter

C = range(4)
bit = [1 << c for c in C]

def passes(x, neighborhoods):
    return all(len({x[j] for j in nb}) >= min(3, len(nb)) for nb in neighborhoods)

def adjacency(k, edges):
    N = [set() for _ in range(k)]
    for i, j in edges:
        N[i].add(j)
        N[j].add(i)
    return N

# Test the apparent wheel obstruction with a real tip on every rim edge.
edges = [(i, (i+1)%4) for i in range(4)] + [(i, 4) for i in range(4)]
for i in range(4):
    edges.extend([(i, 5+i), ((i+1)%4, 5+i)])
N = adjacency(9, edges)
hist = Counter()
example = None
for rim in product(C, repeat=4):
    if any(rim[i] == rim[(i+1)%4] for i in range(4)):
        continue
    for tips in product(C, repeat=4):
        x = rim + (0,) + tips
        if passes(x, N):
            hist[len(set(rim))] += 4  # fixed hub color
            if example is None:
                example = x
print("fully tipped square wheel: labeled valid colorings by rim diversity",
      dict(sorted(hist.items())), "example (rim,hub,tips)", example, flush=True)

# For n>=4 write the rim as (r0,L,word,E); |word|=t=n-3.
# Both poles see the whole word. Every letter of the word sees the
# preceding/following rim colors and both pole colors. Normalize poles to 0,q.
def ok(prev, nxt, q):
    return (bit[prev] | bit[nxt] | 1 | bit[q]).bit_count() >= 3

def project(frontier):
    out = defaultdict(dict)
    for (q, L, first, prev, last, mask), word in frontier.items():
        for E in C:
            if ok(prev, E, q):
                out[q,L,E].setdefault((first,last,mask), word)
    return out

def strong_witness(n, kind, r, subset, words):
    p, qv = n, n+1
    edges = [(i,(i+1)%n) for i in range(n)]
    edges += [(i,h) for h in (p,qv) for i in range(n)]
    if kind == "R":
        edges.remove((n-1,0))
        boundary = [0,p,n-1,qv]
    else:
        edges.remove((0,p))
        boundary = [0,1,p,n-1]
    cycle = list(zip(boundary, boundary[1:]+boundary[:1]))
    a,b = cycle.pop(r)
    children = [edge for j,edge in enumerate(cycle) if subset & (1<<j)]
    k = n+2
    for h,(i,j) in enumerate(children,k):
        edges.extend([(i,h),(j,h)])
    N = adjacency(k+len(children),edges)
    common = N[a] & N[b]
    assert common.intersection(range(2,n-1)) <= {2,n-2}
    for q in (1,0):
        for L,E,r0 in product(C,repeat=3):
            for word in words[q,L,E].values():
                x = (r0,L) + word + (E,0,q)
                if x[a] == x[b] or not any(x[j] not in (x[a],x[b]) for j in common):
                    continue
                if any(x[i]==x[j] for i,j in children):
                    continue
                choices = [[c for c in C if c not in (x[i],x[j])] for i,j in children]
                for tips in product(*choices):
                    if passes(x+tips,N):
                        return x+tips
    return None

frontier = {(q,L,f,L,f,bit[f]): (f,) for q in (0,1) for L in C for f in C}
seen = {}
for t in range(1,51):
    key = frozenset(frontier)
    if t >= 2 and key in seen:
        print("EXACT FRONTIER REPEAT: word lengths", seen[key], t,
              "rim lengths", seen[key]+3, t+3,
              "period", t-seen[key], "states", len(key), flush=True)
        break
    if t >= 2:
        seen[key] = t
    words = project(frontier)
    result = {}
    for kind in ("R","S"):
        missing = [(r,s) for r in range(4) for s in range(8)
                   if strong_witness(t+3,kind,r,s,words) is None]
        result[kind] = missing
    print("rim",t+3,"frontier states",len(key),
          "projected states",sum(map(len,words.values())),
          "missing strong (root,subset) out of 32 per slit type",result,flush=True)
    nxt = {}
    for (q,L,f,prev,last,m),w in frontier.items():
        for z in C:
            if ok(prev,z,q):
                nxt.setdefault((q,L,f,last,z,m|bit[z]),w+(z,))
    frontier = nxt
else:
    print("No exact repeat by word length 50")
```
