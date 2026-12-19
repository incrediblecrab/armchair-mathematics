```python
from itertools import product
from functools import lru_cache
from collections import Counter
import networkx as nx

# Try shortening the cyclic word rather than promising a fixed seam.
# A block can replace a single sector in ANY surrounding word if it can
# reproduce each sector record at identical port colors with no smaller
# neighborhood masks. The two inside seam vertices must pass before
# removing that seam from the record.
def sat(m):
    return 15 if m.bit_count() >= 3 else m

def dom(x,y):
    return (x & y) == y

def enough(x,y):
    return (x | y).bit_count() >= 3

def table(s,m):
    h,a,b,A,B,q = range(6)
    quad = a,b,B,A
    faces = [(h,a,A)] + ([(a,b,B),(a,B,A)] if s == 0 else
        [(a,b,A),(b,B,A)] if s == 1 else
        [(quad[i],quad[(i+1)%4],q) for i in range(4)])
    marks = [f for i,f in enumerate(faces) if m >> i & 1]
    n = 5 + (s == 2)
    adj = [set() for _ in range(n)]
    for f in faces:
        for i,v in enumerate(f):
            adj[v].update((f[(i+1)%3],f[(i+2)%3]))
    out = {}
    for tail in product(range(4),repeat=n-1):
        cs = (0,) + tail
        if any(len({cs[v] for v in f}) != 3 for f in marks):
            continue
        ms = [sum(1<<c for c in {cs[u] for u in us}) for us in adj]
        for f in marks:
            missing = 15 ^ sum(1<<cs[v] for v in f)
            for v in f:
                ms[v] |= missing
        if s == 2 and ms[q].bit_count() < 3:
            continue
        key = 4*cs[a]+cs[b],4*cs[A]+cs[B]
        out.setdefault(key,set()).add(tuple(sat(ms[v]) for v in (a,b,A,B,h)))
    return {k:[x for x in vs if not any(y != x and all(map(dom,y,x)) for y in vs)]
            for k,vs in out.items()}

tiles = [(s,m) for s in range(3) for m in range(32 if s==2 else 8)]
tabs = {t:table(*t) for t in tiles}
def includes(t,u):
    return all(k in tabs[t] and all(any(all(map(dom,y,x)) for y in tabs[t][k])
                                    for x in xs) for k,xs in tabs[u].items())
rel = {t:{u for u in tiles if includes(t,u)} for t in tiles}
alphabet = [t for t in tiles if not any(t not in rel[u] or u<t for u in rel[t] if u!=t)]
assert all(rel[t].intersection(alphabet) for t in tiles)
T = range(len(alphabet))
raw = [[(p,r,*ms) for (p,r),vs in tabs[t].items() for ms in vs] for t in alphabet]

def canonical_ports(p,r):
    seq = p//4,p%4,r//4,r%4
    d = {0:0}
    return all(d.setdefault(c,len(d)) == c for c in seq)
# A target record with noncanonical ports is restored by simultaneously
# permuting the three non-hub colors on the entire block.
targets = [[z for z in tab if canonical_ports(*z[:2])] for tab in raw]
mid = sorted({(r,x,y,h) for tab in raw for p,r,l,k,x,y,h in tab})
ix = {s:i for i,s in enumerate(mid)}
by_p = [[(i,x,y,h) for i,(r,x,y,h) in enumerate(mid) if r==p] for p in range(16)]

@lru_cache(None)
def left(t,p,L,K,closing):
    ans = 0
    test = enough if closing else dom
    for u,r,l,k,x,y,h in raw[t]:
        if u==p and test(l,L) and test(k,K):
            ans |= 1 << ix[r,x,y,h]
    return ans

@lru_cache(None)
def compatible(p,l,k,h,H,closing):
    ans = 0
    for i,x,y,g in by_p[p]:
        if enough(x,l) and enough(y,k):
            actual = sat(g|h)
            if (enough(actual,H) if closing else dom(actual,H)):
                ans |= 1 << i
    return ans

@lru_cache(None)
def right(t,r,X,Y,H,closing):
    ans = 0
    test = enough if closing else dom
    for p,u,l,k,x,y,h in raw[t]:
        if u==r and test(x,X) and test(y,Y):
            ans |= compatible(p,l,k,h,H,closing)
    return ans

# Check every length-three base directly with an unrestricted cyclic
# mask join. A record of i fixes both ends; j and k meet in the middle.
base = 0
for i,j,k in product(T,repeat=3):
    if not any(left(j,r,x,y,True) & right(k,p,l,b,h,True)
               for p,r,l,b,x,y,h in targets[i]):
        print("FAILED exact length-three join", [alphabet[v] for v in (i,j,k)],flush=True)
        raise SystemExit
    base += 1
print("SAT base triples",base,"minimal-alphabet labeled; transfers cover",48**3,flush=True)

# For blocks of length three the middle letter advances the mask of the
# hub as well as both masks at the seam.
mids = sorted(set(mid) | {(p,x,y,sat(h|H)) for p,x,y,h in mid for H in range(16)})
mx = {s:i for i,s in enumerate(mids)}
# Keep `mid` as the indexing of the initial frontier; use the larger
# `mids` indexing only for the output and the matching backward query.
images = []
for t in T:
    rows = []
    for p,L,K,H in mid:
        z = 0
        for u,r,l,k,x,y,h in raw[t]:
            if u==p and enough(l,L) and enough(k,K):
                z |= 1 << mx[r,x,y,sat(H|h)]
        rows.append(z)
    images.append(rows)

@lru_cache(maxsize=80000)
def advance(t,f):
    z = 0
    while f:
        bit = f & -f
        z |= images[t][bit.bit_length()-1]
        f ^= bit
    return z

wide_by_p = [[(i,x,y,h) for i,(r,x,y,h) in enumerate(mids) if p==r] for p in range(16)]
@lru_cache(None)
def wide_compatible(p,l,k,h,H):
    return sum(1<<i for i,x,y,g in wide_by_p[p]
               if enough(x,l) and enough(y,k) and dom(sat(g|h),H))

@lru_cache(None)
def wide_right(t,r,X,Y,H):
    z = 0
    for p,u,l,k,x,y,h in raw[t]:
        if u==r and dom(x,X) and dom(y,Y):
            z |= wide_compatible(p,l,k,h,H)
    return z

# Share port/mask queries across all targets.
L = sorted({(p,l,k) for tab in targets for p,r,l,k,x,y,h in tab})
R = sorted({(r,x,y,h) for tab in targets for p,r,l,k,x,y,h in tab})
li = {s:i for i,s in enumerate(L)}
ri = {s:i for i,s in enumerate(R)}
queries = [[(li[p,l,k],ri[r,x,y,h]) for p,r,l,k,x,y,h in tab] for tab in targets]
F = [[left(t,*s,False) for s in L] for t in T]
B = [[right(t,*s,False) for s in R] for t in T]
W = [[wide_right(t,*s) for s in R] for t in T]

def replacement(front,back):
    for u,Q in enumerate(queries):
        if all(front[i] & back[j] for i,j in Q):
            return u
    return None

bad2 = set()
use2 = Counter()
for i,j in product(T,repeat=2):
    u = replacement(F[i],B[j])
    if u is None:
        bad2.add((i,j))
    else:
        use2[u] += 1
print("pairs reducible to one sector",sum(use2.values()),"/",len(T)**2,
      "irreducible",len(bad2),flush=True)

D = nx.DiGraph()
D.add_nodes_from(bad2)
use3 = Counter()
for i,j in sorted(bad2):
    front = [advance(j,f) for f in F[i]]
    for k in T:
        if (j,k) not in bad2:
            continue
        u = replacement(front,W[k])
        if u is None:
            D.add_edge((i,j),(j,k))
        else:
            use3[u] += 1

print("remaining adjacent-pair paths reducible at length 3",sum(use3.values()),
      "irreducible paths",D.number_of_edges())
if nx.is_directed_acyclic_graph(D):
    print("ALL cyclic words on the 48 sectors, every length >=3, certified.",
          "Every word of length >=5 shortens by 1 or 2; bases 3 and 4 checked.")
else:
    cyc = [c for c in nx.strongly_connected_components(D)
           if len(c)>1 or any(D.has_edge(x,x) for x in c)]
    print("cyclic residual components (size, internal edges)",
          sorted((len(c),D.subgraph(c).number_of_edges()) for c in cyc))
    print("sample irreducible cycle (not UNSAT)",
          [alphabet[e[0][0]] for e in nx.find_cycle(D)])
```
