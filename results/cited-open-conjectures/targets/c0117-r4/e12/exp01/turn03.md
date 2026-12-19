```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, gcd
import networkx as nx

def next_dimensions(prev):
    curr = defaultdict(int)
    for a, f in prev.items():
        for i in range(len(a)):
            if i == 0 or a[i-1] > a[i]:
                curr[a[:i] + (a[i]+1,) + a[i+1:]] += f
        curr[a + (1,)] += f
    return dict(curr)

def transport(left, right, neighbors, want_sample):
    left = {a:w for a,w in left.items() if w}
    right = {b:w for b,w in right.items() if w}
    L, R = sum(left.values()), sum(right.values())
    g = gcd(L,R)
    total = L*(R//g)
    G = nx.DiGraph()
    G.add_weighted_edges_from((("s",a,w*(R//g)) for a,w in left.items()), weight="capacity")
    G.add_weighted_edges_from(((b,"t",w*(L//g)) for b,w in right.items()), weight="capacity")
    for a in left:
        for b in neighbors[a]:
            if b in right:
                G.add_edge(a,b,capacity=total+1)
    res = nx.algorithms.flow.preflow_push(G,"s","t")
    value = res.graph["flow_value"]
    if value == total:
        for a,w in left.items():
            assert sum(res[a][b]["flow"] for b in G.successors(a)) == w*(R//g)
        for b,w in right.items():
            assert sum(res[a][b]["flow"] for a in G.predecessors(b)) == w*(L//g)
        if want_sample:
            print("  positive transport entries:",
                  [(a,b,str(Fraction(res[a][b]["flow"],total)))
                   for a in left for b in G.successors(a) if res[a][b]["flow"]])
        return None

    # Residual source side gives S with Pr_left(S) > Pr_right(N(S)).
    seen, stack = {"s"}, ["s"]
    while stack:
        u = stack.pop()
        for v,e in res[u].items():
            if v not in seen and e["capacity"] > e["flow"]:
                seen.add(v)
                stack.append(v)
    S = sorted(set(left) & seen)
    NS = sorted({b for a in S for b in neighbors[a] if b in right})
    p = Fraction(sum(left[a] for a in S),L)
    q = Fraction(sum(right[b] for b in NS),R)
    assert p-q == Fraction(total-value,total) > 0
    return S,NS,p,q

outcomes = Counter()
first_bad = {}
prev = {():1}
for d in range(1,25):
    dims = next_dimensions(prev)
    assert sum(f*f for f in dims.values()) == factorial(d)
    weights = {law:defaultdict(dict) for law in ("ordinary","tilted")}
    for a,f in dims.items():
        k = a[0]
        if len(a)>1 and a[1]==k:
            down = 0
        else:
            parent = (k-1,)+a[1:] if k>1 else ()
            down = prev[parent]
        weights["ordinary"][k][a] = f*f
        weights["tilted"][k][a] = f*(f-down)
    for k in range(1,d):
        A, B = weights["ordinary"][k], weights["ordinary"][k+1]
        # At widths k,k+1, the padded-gap order is b_i <= a_i+1 for all i>1.
        # Only target tail rows longer than one impose a constraint.
        req = {b:tuple(x-1 for x in b[1:] if x>1) for b in B}
        neighbors = {a:[b for b,r in req.items()
                        if len(r)<len(a) and all(a[i]>=v for i,v in enumerate(r,1))]
                     for a in A}
        for law,W in weights.items():
            if not sum(W[k+1].values()):
                assert law=="tilted" and k+1==d
                continue
            sample = (d,k)==(6,2)
            if sample:
                print("Sample",law,"size",d,"widths",k,k+1)
            bad = transport(W[k],W[k+1],neighbors,sample)
            outcomes[law,"fail" if bad else "pass"] += 1
            if bad and law not in first_bad:
                S,NS,p,q = bad
                first_bad[law] = (d,k)
                print("First Hall obstruction:",law,d,k,"->",k+1,
                      "S =",S,"N(S) =",NS,"masses =",p,q,"excess =",p-q,flush=True)
    prev = dims
    if d in (12,18,22,24):
        print("Through size",d,dict(outcomes),flush=True)
print("First failures:",first_bad)
```
