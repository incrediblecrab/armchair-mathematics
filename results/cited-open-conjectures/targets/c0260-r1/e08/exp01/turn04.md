```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

def ring(n):
    return [(i, (i+1) % n) for i in range(n)]

def options(w):
    n = len(w)
    return [(i, (i+1) % n, c) for i in range(n) for c in range(4)
            if c not in [w[(i+j) % n] for j in (-1, 0, 1, 2)]]

def pairings(v):
    if not v:
        yield ()
    else:
        for i in range(1, len(v)):
            for p in pairings(v[1:i] + v[i+1:]):
                yield ((v[0], v[i]),) + p

def factor_hist(G, early=False):
    vs = sorted(G)
    ix = {v:i for i,v in enumerate(vs)}
    A = [sum(1 << ix[u] for u in G[v]) for v in vs]
    assert all(x.bit_count() == 3 for x in A)
    full = (1 << len(A))-1
    hist = Counter()
    def visit(rest):
        if not rest:
            unseen = full
            odd = 0
            while unseen:
                q = unseen & -unseen
                size = 0
                while q:
                    b = q & -q
                    q ^= b
                    unseen ^= b
                    size += 1
                    q |= A[b.bit_length()-1] & unseen
                odd += size % 2
            hist[odd] += 1
            return early and odd == 0
        a = rest & -rest
        i = a.bit_length()-1
        ns = A[i] & rest
        while ns:
            b = ns & -ns
            ns ^= b
            j = b.bit_length()-1
            A[i] ^= b
            A[j] ^= a
            stop = visit(rest ^ a ^ b)
            A[i] |= b
            A[j] |= a
            if stop:
                return True
        return False
    visit(full)
    return hist

# An equal-letter restriction is needed on the two cross-links doing
# the blocking, but NOT on the chords of the abstract closed leaf.
# Replace a mismatched chord by a diamond with opposite attachment ports.
# Its four-cycle is even; its 2-edge cut preserves non-3-edge-colorability.
W = (0,1,2,0,1,3,2,0,1,2,3)
B = (0,1,2,0,3,1,2,0,1,3,2,0,1,2,3)
lg, cg = options(W), options(B)
assert len(lg) == len(cg) == 3 and all(c == 3 for _,_,c in lg+cg)
assert len({x for a,b,c in cg for x in (a,b)}) == 6
leaves = []
stats = Counter()
for u,v in combinations(range(11),2):
    if W[u] == W[v] or not all({a,b} & {u,v} for a,b,c in lg):
        continue
    for z in range(11):
        if z in (u,v):
            continue
        for chords in pairings(tuple(i for i in range(11) if i not in (u,v,z))):
            if any((a-b) % 11 in (1,10) for a,b in chords):
                continue
            H = nx.Graph(ring(11) + list(chords) + [(x,11) for x in (u,v,z)])
            if factor_hist(H, early=True)[0]:
                continue
            cost = sum(W[a] != W[b] for a,b in chords)
            stats[cost] += 1
            leaves.append((cost, u, v, z, chords))
print("leaf word/gaps", W, lg, "robust base leaves by diamond cost", sorted(stats.items()),
      flush=True)
if not leaves:
    raise SystemExit

# Preserve only the least expensive leaf for each third-port color.
tables = []
for a,b,c in cg:
    table = {}
    for cost,u,v,z,ch in leaves:
        for i,j in [(u,v),(v,u)]:
            p = {W[i]:B[a], W[j]:B[b], 3:3}
            p[next(x for x in range(3) if x not in p)] = next(x for x in range(3) if x not in p.values())
            w = tuple(p[x] for x in W)
            item = (cost, i,j,z,ch,w)
            if w[z] not in table or item < table[w[z]]:
                table[w[z]] = item
    tables.append(table)

best = None
for selected in product(*(t.values() for t in tables)):
    free = [(x,B[x]) for x in range(15) if not any(x in (a,b) for a,b,c in cg)]
    for h,(_,i,j,z,ch,w) in enumerate(selected):
        free.append((15+11*h+z,w[z]))
    groups = [sorted(x for x,k in free if k == c) for c in range(4)]
    residual = [g.pop() for g in groups if len(g) % 2]
    joints = tuple((g[i],g[i+1]) for g in groups+[residual] for i in range(0,len(g),2))
    item = (sum(s[0] for s in selected)+len(residual)//2, selected, joints)
    if best is None or item < best:
        best = item

cost, selected, joints = best
F = [list(range(15))] + [list(range(15+11*h,26+11*h)) for h in range(3)]
G = nx.Graph()
letter = dict(enumerate(B))
for cyc in F:
    G.add_edges_from((cyc[i-1],cyc[i]) for i in range(len(cyc)))
M = []
leafsets = [set(cyc) for cyc in F[1:]]
def add_join(a,b,owner=None):
    if letter[a] == letter[b]:
        M.append((a,b))
        return
    q = len(letter)
    aux = list(range(q,q+4))
    t = min(set(range(4))-{letter[a],letter[b]})
    for x,k in zip(aux,(letter[a],t,letter[b],t)):
        letter[x] = k
    F.append(aux)
    G.add_edges_from((aux[i-1],aux[i]) for i in range(4))
    M.extend([(a,q),(b,q+2),(q+1,q+3)])
    if owner is not None:
        leafsets[owner].update(aux)

for h, ((a,b,_),(_,i,j,z,ch,w)) in enumerate(zip(cg,selected)):
    off = 15+11*h
    letter.update((off+x,k) for x,k in enumerate(w))
# Assign all base letters before numbering any diamonds.
for h, ((a,b,_),(_,i,j,z,ch,w)) in enumerate(zip(cg,selected)):
    off = 15+11*h
    add_join(a,off+i)
    add_join(b,off+j)
    for x,y in ch:
        add_join(off+x,off+y,h)
for a,b in joints:
    add_join(a,b)
assert all(not G.has_edge(a,b) for a,b in M)
G.add_edges_from(M)
assert nx.is_connected(G) and all(G.degree(v)==3 for v in G)
assert sorted(x for e in M for x in e) == sorted(G)
assert all(letter[a]==letter[b] for a,b in M)
assert all(letter[c[i-1]]!=letter[c[i]] for c in F for i in range(len(c)))
assert len(G)==48+4*cost

# Independent oddness lower bound: for each odd-order leaf its three-edge
# closure has no even 2-factor. If a global 2-factor uses two cut edges
# and leaves no odd cycle inside, close the spanning path component via a
# new vertex: its vertex count was odd, hence this yields an even factor.
# If it uses zero cut edges, the leaf's odd order already forces an odd cycle.
for S in leafsets:
    bd = [(u,v) for u in S for v in G[u] if v not in S]
    assert len(bd)==3 and len(S)%2
    H = G.subgraph(S).copy()
    H.add_edges_from([(-1,u) for u,v in bd])
    hist = factor_hist(H)
    assert hist and hist[0]==0
    print("leaf size / boundary / exact closure histogram",len(S),sorted(bd),sorted(hist.items()))
assert sum(len(c)%2 for c in F)==4

norm = lambda e: tuple(sorted(e))
E = sorted(map(norm,G.edges()))
L = nx.line_graph(G)
L = nx.relabel_nodes(L,{e:norm(e) for e in L})
D = dict(nx.all_pairs_shortest_path_length(L))
assert all(letter[a]!=letter[b] or D[norm((a,x))][norm((b,y))]>=3
           for (a,x),(b,y) in combinations(M,2))
opts = []
for cyc in F[:4]:
    opts.append([(norm((a,b)),c) for k,a in enumerate(cyc) for b in [cyc[k-1]]
                 for c in range(4) if all(letter[x]!=c or D[norm((x,y))][norm((a,b))]>=3
                                          for x,y in M)])
ntrans = sum(all(c!=d or D[e][f]>=3 for (e,c),(f,d) in combinations(t,2))
             for t in product(*opts))
print("order, edges, odd cycle lengths, diamond count:",len(G),len(E),list(map(len,F[:4])),cost)
print("center word:",B,"leaf data (cost,cover ports,third port,chords,word):",selected)
print("remaining joins:",joints,"factor cycles:",F,"matching:",M)
print("distance-verified full gap lists:",opts,"compatible transversals:",ntrans,flush=True)
assert ntrans==0

with Glucose4() as s:
    for h in range(len(E)):
        row = list(range(6*h+1,6*h+7))
        s.add_clause(row)
        for x,y in combinations(row,2):
            s.add_clause([-x,-y])
    for h,j in combinations(range(len(E)),2):
        for c in range(6):
            if D[E[h]][E[j]]<=1+(c>=2):
                s.add_clause([-(6*h+c+1),-(6*j+c+1)])
    ans = s.solve()
    print("unrestricted SAT?",ans,flush=True)
    if ans:
        pos = set(s.get_model())
        word = [next(c for c in range(6) if 6*h+c+1 in pos) for h in range(len(E))]
        assert all(word[h]!=word[j] or D[E[h]][E[j]]>=2+(word[h]>=2)
                   for h,j in combinations(range(len(E)),2))
        print("verified unrestricted word in lexicographically sorted edge order:",
              ''.join(map(str,word)))
```
