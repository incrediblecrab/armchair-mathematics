```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
import hashlib, json, os, tempfile
import networkx as nx

# Independent coverage: generate uncolored free trees, then both colorings.
# A root's orbit size times its stabilizer gives the colored automorphism count.
types, by_order = {}, defaultdict(list)
for n in range(1, 13):
    for G in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        color = nx.bipartite.color(G)
        for flip in range(2):
            rows = sorted(v for v in G if color[v] == flip)
            cols = sorted(set(G)-set(rows))
            if max(len(rows), len(cols)) > 7:
                continue
            def rooted(v, parent):
                children = [rooted(w, v) for w in G[v] if w != parent]
                shapes = sorted(s for s, _ in children)
                return ("(" + "".join(shapes) + ")",
                        prod(z for _, z in children) *
                        prod(factorial(k) for k in Counter(shapes).values()))
            roots = [(int(v not in rows), *rooted(v, None)) for v in G]
            key = min(t[:2] for t in roots)
            aut = sum(t[2] for t in roots if t[:2] == key)
            if key in types:
                assert types[key][3] == aut
                continue
            masks = tuple(sum(1 << j for j,w in enumerate(cols) if w in G[v])
                          for v in rows)
            leaves = sum(G.degree(v) == 1 for v in G)
            types[key] = (len(rows), len(cols), masks, aut, n == 1 or n+leaves <= 9)
            by_order[n].append(key)

def assemble(F):
    H, j = [], 0
    for key in F:
        a,b,R,_,_ = types[key]
        H.extend(x << j for x in R)
        j += b
    assert len(H) == j == 7 and sum(x.bit_count() for x in H) == 11
    return tuple(H)

covered = Counter()
live = []
for sizes in combinations_with_replacement(range(1,13),3):
    if sum(sizes) != 14:
        continue
    for F in product(*(by_order[m] for m in sizes)):
        if any(sizes[z] == sizes[z+1] and F[z] > F[z+1] for z in range(2)):
            continue
        if sum(types[k][0] for k in F) != 7:
            continue
        aut = prod(types[k][3] for k in F)*prod(factorial(t) for t in Counter(F).values())
        w, rem = divmod(factorial(7)**2, aut)
        assert not rem
        covered["all-orbits"] += 1
        covered["all-labeled"] += w
        if all(types[k][4] for k in F):
            live.append((sizes,F,w,assemble(F)))
            covered["bounded-orbits"] += 1
            covered["bounded-labeled"] += w

@lru_cache(None)
def all_labeled(a,b,k):
    if not k:
        return int(a+b == 0)
    if a+b < k:
        return 0
    if not a:
        return int(b == k)
    result = all_labeled(a-1,b,k-1)
    for i in range(1,a+1):
        for j in range(1,b+1):
            result += (comb(a-1,i-1)*comb(b,j)*i**(j-1)*j**(i-1)
                       *all_labeled(a-i,b-j,k-1))
    return result

assert covered["all-labeled"] == all_labeled(7,7,3)
assert (len(live),covered["bounded-labeled"]) == (64,285988500)
print("Independent colored-tree coverage:",dict(covered),flush=True)

# Forbid the rectangle (selected high rows) x (t selected low columns).
# Low columns have residual degrees 4 for four matched, 5 for three unmatched.
# Return the least possible number of matched columns among the t, or 8.
@lru_cache(None)
def min_matched(inside,outside,t,level):
    a = len(inside)
    for u in range(max(0,t-3),min(4,t)+1):
        v = t-u
        if (max(inside,default=0) > 7-t or
            (u and 4 > 7-a) or (v and 5 > 7-a)):
            continue
        if level >= 1 and (sum(inside) > (4-u)*min(4,a)+(3-v)*min(5,a)
                       or 4*u+5*v > sum(min(z,t) for z in outside)):
            continue
        if level == 2:
            G = nx.DiGraph()
            for i,z in enumerate(inside+outside):
                G.add_edge("s",i,capacity=z)
                for j in range(t if i<a else 0,7):
                    G.add_edge(i,7+j,capacity=1)
            for j,z in enumerate([4]*u+[5]*v+[4]*(4-u)+[5]*(3-v)):
                G.add_edge(7+j,"t",capacity=z)
            if nx.maximum_flow_value(G,"s","t",flow_func=nx.algorithms.flow.edmonds_karp) != 31:
                continue
        return u
    return 8

def tables(H,level):
    demand = [6-x.bit_count() for x in H]
    R = []
    for A in range(128):
        ins,out = (tuple(sorted(demand[i] for i in range(7) if (A>>i & 1)==b))
                   for b in (1,0))
        R.append([min_matched(ins,out,t,level) for t in range(8)])
    return R

bits = [tuple(i for i in range(7) if A>>i & 1) for A in range(128)]
def domains(H,level):
    T = tuple(sum(1<<i for i in range(7) if H[i]>>j & 1) for j in range(7))
    R,C = tables(H,level),tables(T,level)
    E = {(i,j):set() for i in range(7) for j in bits[H[i]]}
    for A in range(1,128):
        # For a sole crossing to j, j is hit once; all remaining selected
        # high columns must lie outside the neighborhood of A.
        hits = [i for i in bits[A] for j in ()]  # overwritten below
        hits = [tuple(i for i in bits[A] if H[i]>>j & 1) for j in range(7)]
        free = sum(1<<j for j in range(7) if not hits[j])
        for j in range(7):
            if len(hits[j]) != 1:
                continue
            dom = E[hits[j][0],j]
            sub = free
            while True:
                B = sub | (1<<j)
                t = 11-len(bits[A])-len(bits[B])
                for c in range(max(0,t-7),min(7,t)+1):
                    if C[B][c]+R[A][t-c] <= 4:
                        dom.add(len(bits[A])+c)
                if sub == 0:
                    break
                sub = (sub-1)&free
    return E

# Exact tree DP for the size relaxation: a head pays x=|U|, a tail
# pays 11-x=|V|. At each vertex the independent child subtrees can
# attain their separate minima. Store a failed component root as witness.
def packing_failure(E):
    adj = [[] for _ in range(14)]
    for i,j in E:
        adj[i].append(j+7)
        adj[j+7].append(i)
    seen = set()
    def cost(v,x):
        return 11-x if v<7 else x
    def visit(v,parent):
        seen.add(v)
        cap = 8+len(adj[v])
        for w in adj[v]:
            if w == parent:
                continue
            support = visit(w,v)
            if not support:
                return ()
            cap -= min(cost(v,x) for x in support)
        if parent is None:
            return (0,) if cap >= 0 else ()
        e = (v,parent-7) if v<7 else (parent,v-7)
        return tuple(x for x in E[e] if cost(v,x)<=cap)
    for v in range(14):
        if v not in seen and not visit(v,None):
            return v
    return None

stats = [Counter() for _ in range(3)]
records = []
for sizes,F,w,H in live:
    rec = dict(sizes=sizes,tree_keys=F,weight=w,high_row_masks=H,levels=[])
    for level in range(3):
        E = domains(H,level)
        bad = sorted(e for e,D in E.items() if not D)
        root = None if bad else packing_failure(E)
        stage = "single" if bad else "packing" if root is not None else "survives"
        stats[level][stage] += 1
        rec["levels"].append(dict(stage=stage,empty_edges=bad,failed_root=root,
                                  tail_sizes=[(i,j,sorted(D)) for (i,j),D in sorted(E.items())]))
    records.append(rec)
    if rec["levels"][2]["stage"] != "single":
        print("Exact exceptional orbit:",sizes,"weight",w,"H",H,
              "certificate",rec["levels"][2],flush=True)

print("Individual capacities / aggregate capacities / integral flows:",
      [dict(c) for c in stats],flush=True)
print("Flow/inequality cache:",min_matched.cache_info())
print("Simplest sufficient test per orbit:",dict(Counter(
    next((i for i,x in enumerate(r["levels"]) if x["stage"] != "survives"),3)
    for r in records)))
assert stats[2] == Counter(single=62,packing=2)
raw = json.dumps(dict(coverage=dict(covered),records=records),sort_keys=True,
                 separators=(",",":")).encode()
with tempfile.NamedTemporaryFile(prefix="k4n14-independent-",suffix=".json",
                                 delete=False) as f:
    f.write(raw)
    path = f.name
with open(path,"rb") as f:
    assert f.read() == raw
print("Coverage, all edge domains and exclusion witnesses:",path,
      "bytes",len(raw),"sha256",hashlib.sha256(raw).hexdigest(),flush=True)
```
