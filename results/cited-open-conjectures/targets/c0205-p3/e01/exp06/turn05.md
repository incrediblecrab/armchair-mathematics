```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
import networkx as nx

# Resolve the joint question at the requested starting parameters:
# among actually strongly 3-connected routings, how many heavy arcs
# are critical? Keep the same representatives as in the first run.
I = range(4)
P = list(permutations(I))
K = [(i,j) for i in I for j in I if i != j]
def canon(M):
    return min(tuple(sorted((p[i],p[j]) for i,j in M)) for p in P)

shapes = sorted({canon(M) for M in combinations(K,3)})
trees = defaultdict(list)
for H in combinations([(i,j) for i in I for j in I],7):
    G = nx.Graph()
    G.add_nodes_from(range(8))
    G.add_edges_from((i,4+j) for i,j in H)
    if nx.is_tree(G):
        trees[tuple(G.degree(i) for i in I),
              tuple(G.degree(4+j) for j in I)].append(H)
assert sum(map(len,trees.values())) == 4096

def vertex(x,b):
    return x if x < 3 else x+8*b

def quotient(E,mults):
    n = 2*(3+8*len(mults))
    bit = [1<<i for i in range(n)]
    base = [0]*n
    cap = bytearray(n*n)
    def edge(x,y,c):
        assert not cap[x*n+y] and not cap[y*n+x]
        base[x] |= bit[y]
        cap[x*n+y] = c
    for v in range(n//2):
        edge(2*v,2*v+1,1 if v<3 else mults[(v-3)//8])
    for b,c in enumerate(mults):
        for u,v in E:
            edge(2*vertex(u,b)+1,2*vertex(v,b),c)

    def flow(u,v,delete=False):
        s,t = 2*u+1,2*v
        rows,res = base.copy(),cap.copy()
        if delete:
            assert res[s*n+t] == 1
            rows[s] ^= bit[t]
            res[s*n+t] = 0
        for f in range(3):
            # BFS records parents only for vertices discovered before t.
            unseen = ((1<<n)-1) ^ bit[s]
            par = [-1]*n
            q = [s]
            for x in q:
                add = rows[x] & unseen
                if add & bit[t]:
                    par[t] = x
                    break
                unseen ^= add
                while add:
                    lo = add & -add
                    y = lo.bit_length()-1
                    par[y] = x
                    q.append(y)
                    add ^= lo
            if par[t] < 0:
                return f
            y = t
            while y != s:
                x = par[y]
                res[x*n+y] -= 1
                if not res[x*n+y]:
                    rows[x] ^= bit[y]
                res[y*n+x] += 1
                rows[y] |= bit[x]
                y = x
        return 3
    return flow

def classify(E,H,pa,pb,m):
    same = quotient(E,(1,m-1))
    vals = tuple(same(3+i,7+j,True) for i,j in H)
    assert min(vals) >= 2
    # If attachments repeat, the distinct entry targets or exit sources
    # already separate the following pair. Confirm its flow exactly.
    if len(set(pa)) < 3:
        assert same(0,7) < 3
        return False,vals
    if len(set(pb)) < 3:
        assert same(3,0) < 3
        return False,vals
    for u in range(11):
        for v in range(11):
            if u!=v and same(u,v)<3:
                return False,vals
    cross = quotient(E,(1,1,m-2))
    for u in range(3,11):
        for v in range(11,19):
            if cross(u,v)<3:
                return False,vals
    return True,vals

counts = {4:Counter(),5:Counter()}
diff = 0
best = None
for ma in shapes:
    pa = tuple(sorted(j for i,j in ma))
    rd = tuple(1+sum(x==i for x,y in ma) for i in I)
    for mb in shapes:
        cd = tuple(1+sum(y==j for x,y in mb) for j in I)
        for pb in sorted(set(permutations(i for i,j in mb))):
            for H in trees[rd,cd]:
                E = ([(3+i,3+j) for i,j in K if (i,j) not in ma] +
                     [(7+i,7+j) for i,j in K if (i,j) not in mb] +
                     [(3+i,7+j) for i,j in H] +
                     [(p,3+pa[p]) for p in range(3)] +
                     [(7+pb[p],p) for p in range(3)])
                results = [classify(E,H,pa,pb,m) for m in (4,5)]
                diff += results[0] != results[1]
                for m,(strong,vals) in zip((4,5),results):
                    counts[m][strong,vals.count(2)] += 1
                strong,vals = results[0]
                if strong and (best is None or vals.count(2)>best[0]):
                    best = (vals.count(2),ma,mb,pa,pb,H,vals,E)
for m in (4,5):
    assert sum(counts[m].values()) == 14268
    print("m =",m,"(intact strong, #deleted heavy endpoint flows equal to 2):",
          sorted(counts[m].items()))
print("tuples differing between multiplicities in intact verdict or any heavy flow:",diff)

# Independently verify the strongest near miss on the ordinary, expanded
# digraph by enumerating every S of size <=2; report actual detour paths.
if best is not None:
    score,ma,mb,pa,pb,H,vals,E = best
    print("best strongly connected representative: missing A, missing B, port entries,"
          " port exits, heavy tree, deleted flows:",(ma,mb,pa,pb,H,vals))
    for m in (4,5):
        G = nx.DiGraph()
        G.add_edges_from((vertex(u,b),vertex(v,b)) for b in range(m) for u,v in E)
        n = len(G)
        full = (1<<n)-1
        def deletion_check(skip):
            adj = [0]*n
            rev = [0]*n
            for u,v in G.edges:
                if (u,v) != skip:
                    adj[u] |= 1<<v
                    rev[v] |= 1<<u
            def reaches_all(rows,alive):
                seen = q = alive & -alive
                while q:
                    lo = q & -q
                    q ^= lo
                    new = rows[lo.bit_length()-1] & alive & ~seen
                    q |= new
                    seen |= new
                return seen == alive
            bad = []
            tested = 0
            for size in range(3):
                for S in combinations(range(n),size):
                    alive = full ^ sum(1<<v for v in S)
                    tested += 1
                    if not reaches_all(adj,alive) or not reaches_all(rev,alive):
                        bad.append(S)
            return tested,bad
        tested,bad = deletion_check(None)
        assert not bad
        cuts = []
        for (i,j),f in zip(H,vals):
            e = (3+i,7+j)
            _,bad = deletion_check(e)
            assert bool(bad) == (f==2)
            cuts.append((e,len(bad),bad[:1]))
        print("ordinary m,n,|A|,degree-pair counts, intact deletion sets tested:",
              m,n,G.number_of_edges(),dict(Counter((G.in_degree(v),G.out_degree(v))
              for v in G)),tested)
        print("heavy arc, #disconnecting deletion sets, first separator:",cuts)
        if 3 in vals:
            i,j = H[vals.index(3)]
            u,v = 3+i,7+j
            G.remove_edge(u,v)
            print("redundant arc",(u,v),"three ordinary disjoint detours:",
                  list(nx.node_disjoint_paths(G,u,v)))
```
