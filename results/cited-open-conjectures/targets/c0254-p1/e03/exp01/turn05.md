```python
from collections import Counter, defaultdict
from itertools import product
from time import monotonic
import networkx as nx

# Open an edge uv of a cubic kernel: delete uv and insert terminal links
# L--u and v--R. Decorate EVERY remaining edge and both links independently.
# e,a,b,c are the four hardest two-terminal tables from the previous test.
# c = [e;a|a;e]. Usage at L and R is retained separately, so we can test
# both open-table dominance and identifying L=R at a black root.
def symmetric(t00, t01):
    flip = lambda q: tuple((a,b,-z) for a,b,z in q)
    return (tuple(t00), tuple(t01), flip(t01), flip(t00))

T = (
    symmetric([(1,1,0)], [(0,0,0)]),
    symmetric([(0,0,0)], [(0,1,0),(1,0,0)]),
    symmetric([(0,0,0),(0,0,1)], [(0,1,1),(1,0,-1)]),
    symmetric([(0,0,1),(1,1,-1)], [(0,0,0),(0,1,1),(1,0,-1)]),
)
names = "eabc"

def analyze(n, edges, label):
    start = monotonic()
    m = len(edges)
    layouts = 4**m
    ALL = (1 << layouts)-1
    L,R = n,n+1
    endmask = (1 << L) | (1 << R)
    keep = [endmask]*(m+1)
    for k in reversed(range(m)):
        u,v = edges[k]
        keep[k] = keep[k+1] | (1<<u) | (1<<v)

    transitions = {}
    for k,(u,v) in enumerate(edges):
        for l,r in product(range(2),repeat=2):
            transitions[k,l,r] = tuple(
                tuple(((a<<u)|(b<<v),z) for a,b,z in t[2*l+r]) for t in T)

    out = [defaultdict(int),defaultdict(int)]
    for right in range(2):
        dest = out[right]
        for x0 in range(1<<n):
            x = x0 | (right<<R)  # left endpoint white; use reversal later
            dp = {(0,x0.bit_count()-n//2):1}
            for k,(u,v) in enumerate(edges):
                trans = transitions[k, (x>>u)&1, (x>>v)&1]
                nex = defaultdict(int)
                stride = 1 << (2*k)
                live = keep[k+1]
                for (used,j),old in dp.items():
                    for digit,choices in enumerate(trans):
                        sh = old << (digit*stride)
                        for need,z in choices:
                            if not (need & used):
                                nex[(live & (used|need),j+z)] |= sh
                dp = nex
            for (use,z),bits in dp.items():
                dest[(int(bool(use&(1<<L))),int(bool(use&(1<<R))),z)] |= bits

    # Capacity-downward dominance: a demand may use fewer incidences than
    # advertised, but its signed imbalance and endpoint colors must match.
    cover = []
    for t in T:
        bits = ALL
        for right in range(2):
            for a,b,z in t[right]:
                ok = 0
                for i,j in product(range(a+1),range(b+1)):
                    ok |= out[right].get((i,j,z),0)
                bits &= ok
        cover.append(bits)
    covered = 0
    for bits in cover:
        covered |= bits
    uncovered = ALL ^ covered

    # White-root run: reversing gives black-root D=1-2*z.
    # Hence 1 in S means z=0 with at most one used root incidence,
    # and -1 in F means z=1 with no used root incidence.
    s = 0
    for i,j in ((0,0),(0,1),(1,0)):
        s |= out[0].get((i,j,0),0)
    f = out[0].get((0,0,1),0)
    bad = ALL & ~(s|f)
    print(label, "oriented edges",edges,"layouts",layouts,
          "open cover counts e,a,b,c",[v.bit_count() for v in cover],
          "no open cover",uncovered.bit_count(),
          "closed: S-only,F-only,both,neither",
          [(s&~f).bit_count(),(f&~s).bit_count(),(s&f).bit_count(),bad.bit_count()],
          "seconds",round(monotonic()-start,2),flush=True)

    for desc,mask in (("ROOT FAILURE",bad),("NEW OPEN TYPE",uncovered)):
        for _ in range(min(3,mask.bit_count())):
            bit = mask & -mask
            mask -= bit
            ix = bit.bit_length()-1
            words = "".join(names[(ix>>(2*k))&3] for k in range(m))
            table = []
            for o in out:
                rows = {q for q,bs in o.items() if bs & bit}
                table.append(sorted((a,b,z) for a,b,z in rows
                                    if not any((i,j,z) in rows and (i,j)!=(a,b)
                                               for i,j in product(range(a+1),range(b+1)))))
            S = sorted({1-2*z for (i,j,z),bs in out[0].items() if i+j<=1 and bs&bit})
            F = sorted({1-2*z for (i,j,z),bs in out[0].items() if i+j==0 and bs&bit})
            print(desc, label, words, "minimal open tables 00,01",table,
                  "black-root S,F",S,F,flush=True)
    return uncovered.bit_count(),bad.bit_count()

def cut(g,u,v):
    n=len(g)
    return [(n,u)] + sorted((a,b) for a,b in g.edges() if {a,b}!={u,v}) + [(v,n+1)]

start=monotonic()
analyze(2,[(2,0),(0,1),(0,1),(1,3)],"three parallel edges")
k4=nx.complete_graph(4)
k33=nx.complete_bipartite_graph(3,3)
prism=nx.circular_ladder_graph(3)
for label,g,u,v in [("K4",k4,0,1),("K3,3",k33,0,3),
                     ("prism triangle edge",prism,0,1),("prism rung",prism,0,3)]:
    if monotonic()-start>205:
        print("stopping between complete kernel orbits",flush=True)
        break
    analyze(len(g),cut(g,u,v),label)
```
