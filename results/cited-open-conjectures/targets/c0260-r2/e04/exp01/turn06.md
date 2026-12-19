```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import base64, zlib, time
import networkx as nx
from pysat.solvers import Solver

packed = 'c-qaDO^<^h5Qgvjr(UM)2Gbr`52i<(?4gGq++_cMvI7i)Rns<#m4vFpFg(tey<MsPJp(6Pz@q|nXkY;1C%$MWiw~%Ie(^j)hT>^i$7_hlDY6YG>_o+BWs7LDd)pgwJFH(q7lh}JoA8;iXUKON@zFh>lWG{?Nk09EFW5?ammgMaoF!#Nspf@X+n=q_pI^(#$7t98=vMIki7K5+-n9oWXl(Wl!M2HJ(-MVSn(*I!e6<r=>^Z)Yf9)W?^|tX{n16Vh&-8qhEAEDG?7wP`&qm?)^@}{d?VSH8@u^V1e>3&_>9@YIe%I(Ph<w!)Usaaxf&VD@FID8${wo<@JH@94`M0qDy|urr%2%Mj6!?C;++T|KXBpqd+t~Z}1LOGWaeU(&tkj?P-2bNdOva~V^Wy)1rRuj}{uSsiFXrDr{o-yI'
parents = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(packed)).splitlines()]
assert len(parents)==21
def edge(u,v):
    return min(u,v),max(u,v)
def edges(G):
    return sorted(edge(u,v) for u,v in G.edges())
def sig(G):
    return tuple(sorted(tuple(sorted(Counter(d.values()).items())) for _,d in nx.all_pairs_shortest_path_length(G)))
def masks(G):
    M = dict.fromkeys(edges(G),0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            M[edge(u,v)] |= 1<<k
    return M

def cut_sides(G):
    M = masks(G)
    by = defaultdict(list)
    for e,f in combinations(M,2):
        by[M[e]^M[f]].append((e,f))
    for group in by.values():
        for (e,f),(g,h) in combinations(group,2):
            if f>=g or len(set(e+f+g+h))!=8:
                continue
            H = G.copy()
            H.remove_edges_from((e,f,g,h))
            S = list(nx.connected_components(H))
            if len(S)==2 and all(H.subgraph(s).number_of_edges()>=len(s) for s in S):
                assert all((u in S[0])!=(v in S[0]) for u,v in (e,f,g,h))
                yield S

def eligible(G):
    if not nx.is_connected(G) or any(d!=3 for _,d in G.degree()):
        return False
    if any(len({v}|set(G[v])|{x for w in G[v] for x in G[w]})!=10 for v in G):
        return False
    M = masks(G)
    by = {v:k for k,v in M.items()}
    return (0 not in by and len(by)==len(M) and
            not any((g:=by.get(M[e]^M[f])) is not None and not (set(e)&set(f)&set(g))
                    for e,f in combinations(M,2)))

frags, ports, aut = [],[],[]
fb = defaultdict(list)
pb = defaultdict(list)
for i,G in enumerate(parents):
    pb[sig(G)].append(i)
def intern(H):
    key = sig(H)
    for i in fb[key]:
        if nx.is_isomorphic(frags[i],H):
            return i
    F = nx.relabel_nodes(H,dict(zip(sorted(H),range(len(H)))))
    P = sorted(v for v,d in F.degree() if d==2)
    assert len(P)==4 and all(d in (2,3) for _,d in F.degree())
    i = len(frags)
    fb[key].append(i)
    frags.append(F)
    ports.append(P)
    aut.append(sorted({tuple(P.index(a[v]) for v in P)
                       for a in nx.isomorphism.GraphMatcher(F,F).isomorphisms_iter()}))
    return i

# Use 2-factor signatures only to reconstruct missing parents of the fragment
# inventory. No packing-colorability test is performed on two-fragment gluings.
@lru_cache(None)
def profiles(i):
    F,P = frags[i],ports[i]
    n = len(F)
    A = [sum(1<<w for w in F[v]) for v in range(n)]
    mate = [-1]*n
    def matching(U):
        if not U:
            yield None
            return
        bit = U&-U
        v = bit.bit_length()-1
        U ^= bit
        opts = A[v]&U
        while opts:
            b = opts&-opts
            opts ^= b
            w = b.bit_length()-1
            mate[v],mate[w] = w,v
            yield from matching(U^b)
            mate[v]=mate[w]=-1
    best = {}
    for k in (0,2,4):
        for C in combinations(range(4),k):
            unmatched = sum(1<<v for j,v in enumerate(P) if j not in C)
            allv = (1<<n)-1
            for _ in matching(allv^unmatched):
                A2 = [a if m<0 else a^(1<<m) for a,m in zip(A,mate)]
                U = allv
                paths = []
                for j in C:
                    v = P[j]
                    if not (U>>v)&1:
                        continue
                    length = 0
                    while True:
                        U ^= 1<<v
                        opts = A2[v]&U
                        if not opts:
                            break
                        assert opts.bit_count()==1
                        v = opts.bit_length()-1
                        length += 1
                    h = P.index(v)
                    assert h in C and j<h
                    paths.append((j,h,length%2))
                odd = 0
                while U:
                    v = (U&-U).bit_length()-1
                    size = 0
                    while True:
                        U ^= 1<<v
                        size += 1
                        opts = A2[v]&U
                        if not opts:
                            break
                        v = (opts&-opts).bit_length()-1
                    odd += size%2
                t = tuple(paths)
                best[t] = min(odd,best.get(t,n))
    return best

@lru_cache(None)
def perm_profiles(i,p):
    return tuple((tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),k) for a,b,k in t)),odd)
                 for t,odd in profiles(i).items())

def oddness(i,j,p):
    # p maps right port indices to left port indices.
    best = 100
    for s,a in profiles(i).items():
        for t,b in perm_profiles(j,p):
            if len(t)!=len(s) or a+b>=best:
                continue
            if tuple(x[:2] for x in t)==tuple(x[:2] for x in s):
                extra = sum(x[2]^y[2] for x,y in zip(s,t))
            elif len(s)==2:
                extra = sum(x[2] for x in s+t)%2
            else:
                continue
            best = min(best,a+b+extra)
            if best<4:
                return best
    return best

def glued(i,j,p):
    n = len(frags[i])
    G = nx.disjoint_union(frags[i],frags[j]) if False else frags[i].copy()
    G.add_edges_from((u+n,v+n) for u,v in frags[j].edges())
    G.add_edges_from((ports[i][p[k]],n+ports[j][k]) for k in range(4))
    return G

def add_parent(G,origin):
    key = sig(G)
    if any(nx.is_isomorphic(G,parents[i]) for i in pb[key]):
        return
    i = len(parents)
    pb[key].append(i)
    parents.append(G)
    print('Recovered parent',i,'from fragments/bijection',origin,flush=True)

read = 0
cut_total = 0
usual = set()
tried = set()
start = time.monotonic()
while True:
    while read<len(parents):
        for S in cut_sides(parents[read]):
            cut_total += 1
            usual.add(tuple(sorted(intern(parents[read].subgraph(s).copy()) for s in S)))
        read += 1
    print('Inventory so far: parents, cuts, distinct fragments:',read,cut_total,len(frags),flush=True)
    if read>=31 or time.monotonic()-start>160:
        break
    pairs = [(i,j) for i in range(len(frags)) for j in range(i,len(frags))
             if len(frags[i])+len(frags[j])==44 and (i,j) not in tried]
    pairs.sort(key=lambda t:(t not in usual,t))
    if not pairs:
        break
    for i,j in pairs:
        tried.add((i,j))
        done = set()
        for p in permutations(range(4)):
            if p in done:
                continue
            done.update(tuple(a[p[b[k]]] for k in range(4)) for a in aut[i] for b in aut[j])
            if oddness(i,j,p)!=4:
                continue
            G = glued(i,j,p)
            if eligible(G):
                add_parent(G,(i,j,p))
        if len(parents)>=31 or time.monotonic()-start>150:
            break

print('Inventory by order:',sorted(Counter(map(len,frags)).items()),flush=True)
data = b'\n'.join(nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G,ordering='sorted'),
                                     header=False).strip() for G in parents)
print('Parent graph6 archive:',base64.b85encode(zlib.compress(data,9)).decode(),flush=True)

def template_tests(i):
    F,P = frags[i],ports[i]
    H = F.copy()
    n = len(F)
    H.add_edges_from((v,n+j) for j,v in enumerate(P))
    E = edges(H)
    cnf = []
    for h,e in enumerate(E):
        row = list(range(6*h+1,6*h+7))
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
        for t,f in enumerate(E[:h]):
            if set(e)&set(f):
                cs = range(6)
            elif any(H.has_edge(u,v) for u in e for v in f):
                cs = range(2,6)
            else:
                continue
            cnf.extend([-(6*h+c+1),-(6*t+c+1)] for c in cs)
    with Solver(name='g4',bootstrap_with=cnf) as s:
        for q in P[1:]:
            left = {P[0],q}
            units = []
            for t,(u,v) in enumerate(E):
                if v>=n:
                    units.append(6*t+1)
                else:
                    for w in set((u,v))&set(P):
                        units.extend(-(6*t+c+1) for c in ((2,3) if w in left else (4,5)))
            if not s.solve(assumptions=units):
                yield q,None
                continue
            pos = {k for k in s.get_model() if k>0}
            C = [next(c for c in range(6) if 6*t+c+1 in pos) for t in range(len(E))]
            for c in range(6):
                M = {e for e,k in zip(E,C) if k==c}
                V = {v for e in M for v in e}
                assert len(V)==2*len(M)
                if c>=2:
                    assert set(edges(H.subgraph(V)))==M
            for (u,v),c in zip(E,C):
                if v>=n:
                    assert c==0
                elif c>=2:
                    assert all((w in left)==(c in (4,5)) for w in set((u,v))&set(P))
            yield q,''.join(str(c) for (_,v),c in zip(E,C) if v<n)

hist = Counter()
for i,F in enumerate(frags):
    rows = list(template_tests(i))
    hist[len(F),sum(c is not None for _,c in rows)] += 1
    if any(c is None for _,c in rows):
        print('Template misses (not coloring failures):',i,edges(F),ports[i],rows,flush=True)
print('(order, directional splits realized out of 3) -> fragment count:',sorted(hist.items()))
print('Certified split tests:',sum(k*v for (_,k),v in hist.items()),'of',3*len(frags))
```
