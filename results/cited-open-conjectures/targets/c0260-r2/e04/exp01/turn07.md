```python
from itertools import combinations
from collections import defaultdict, Counter
import base64, zlib, time
import networkx as nx

# Recover the remaining parent types for the mixed-ring inventory. Relocate a
# subdividing pair, without testing packing colorability on pairwise gluings.
archive = 'c-qaDO^<^h5Qgvjr(UM)2Gbr`52i<(?4gGq++_cMvI7i)Rns<#m4vFpFg(tey<MsPJp(6Pz@q|nXkY;1C%$MWiw~%Ie(^j)hT>^i$7_hlDY6YG>_o+BWs7LDd)pgwJFH(q7lh}JoA8;iXUKON@zFh>lWG{?Nk09EFW5?ammgMaoF!#Nspf@X+n=q_pI^(#$7t98=vMIki7K5+-n9oWXl(Wl!M2HJ(-MVSn(*I!e6<r=>^Z)Yf9)W?^|tX{n16Vh&-8qhEAEDG?7wP`&qm?)^@}{d?VSH8@u^V1e>3&_>9@YIe%I(Ph<w!)Usaaxf&VD@FID8${wo<@JH@94`M0qDy|urr%2%Mj6!?C;++T|KXBpqd+t~Z}1LOGWaeU(&tkj?P-2bNdOva~V^Wy)1rRuj}{uSsiFXrDr{o-yI'
parents = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(archive)).splitlines()]
assert len(parents)==21
deadline = time.monotonic()+225

def edge(u,v):
    return min(u,v),max(u,v)

def levels(G):
    D = {}
    for u,dist in nx.all_pairs_shortest_path_length(G):
        D[u] = tuple(sorted(Counter(dist.values()).items()))
    nx.set_node_attributes(G,D,'level')
    return tuple(sorted(D.values()))

def known(G,table):
    bucket = table[levels(G)]
    if any(nx.is_isomorphic(G,H,node_match=lambda a,b:a['level']==b['level']) for H in bucket):
        return True
    bucket.append(G)
    return False

def bits(U):
    while U:
        t = U&-U
        yield t.bit_length()-1
        U ^= t

def factors(G):
    n = len(G)
    A = [sum(1<<w for w in G[v]) for v in range(n)]
    ei = {e:i for i,e in enumerate(sorted(edge(u,v) for u,v in G.edges()))}
    eb = [{w:1<<ei[edge(v,w)] for w in G[v]} for v in range(n)]
    mate = [-1]*n
    def visit(U):
        if U:
            v = (U&-U).bit_length()-1
            rest = U^(1<<v)
            for w in bits(A[v]&rest):
                mate[v],mate[w] = w,v
                yield from visit(rest^(1<<w))
            return
        left = (1<<n)-1
        cycles = []
        while left:
            start = (left&-left).bit_length()-1
            prev,v = -1,start
            mask = 0
            while True:
                left ^= 1<<v
                opts = A[v]^(1<<mate[v])
                if prev>=0:
                    opts ^= 1<<prev
                w = (opts&-opts).bit_length()-1
                mask |= eb[v][w]
                if w==start:
                    break
                prev,v = v,w
            cycles.append(mask)
        yield cycles
    yield from visit((1<<n)-1)

def oddness_four(G):
    four = False
    for cycles in factors(G):
        o = sum(c.bit_count()%2 for c in cycles)
        if o<4:
            return False
        four |= o==4
    return four

def cyclic4(G):
    M = dict.fromkeys(sorted(edge(u,v) for u,v in G.edges()),0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            M[edge(u,v)] |= 1<<k
    by = {v:k for k,v in M.items()}
    if 0 in by or len(by)!=len(M):
        return False
    return not any((g:=by.get(M[e]^M[f])) is not None and not (set(e)&set(f)&set(g))
                   for e,f in combinations(M,2))

def candidate_extensions(H):
    n = len(H)
    E = sorted(edge(u,v) for u,v in H.edges())
    ei = {e:i for i,e in enumerate(E)}
    N = [set(H[v]) for v in range(n)]
    if any(N[u]&N[v] for u,v in E):
        return
    squares = set()
    for u,v in combinations(range(n),2):
        for a,b in combinations(N[u]&N[v],2):
            squares.add(sum(1<<ei[edge(w,x)] for w in (u,v) for x in (a,b)))
    possible = []
    for i,(a,b) in enumerate(E):
        possible.append(sum(1<<j for j,(c,d) in enumerate(E) if j>i and
                            {a,b,c,d}.isdisjoint(()) and len({a,b,c,d})==4 and
                            not ((N[a]|N[b])&{c,d}) and
                            all(S&((1<<i)|(1<<j)) for S in squares)))
    for C in factors(H):
        odd = [c for c in C if c.bit_count()%2]
        o = len(odd)
        if o>4:
            continue
        union = sum(C)
        O = sum(odd)
        for c in C:
            if o==0 or (o==2 and c&O):
                forbidden = union
            elif o==2:
                forbidden = O|c
            elif c&O:
                forbidden = O^c
            else:
                continue
            keep = ~forbidden
            for i in bits(c):
                possible[i] &= keep
        if not any(possible):
            return
    for i,r in enumerate(possible):
        for j in bits(r):
            a,b = E[i]
            c,d = E[j]
            G = H.copy()
            G.remove_edges_from((E[i],E[j]))
            G.add_edges_from(((a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)))
            yield G

def scan():
    recognized,reduced = defaultdict(list),defaultdict(list)
    for G in parents:
        assert not known(G,recognized)
    nred = ncan = 0
    for p,G in enumerate(parents):
        for u,v in list(G.edges()):
            if time.monotonic()>deadline or len(parents)>=31:
                print('Stopped at parent',p,'reductions',nred,'extensions surviving filter',ncan)
                return
            H = G.copy()
            H.remove_nodes_from((u,v))
            H.add_edge(*(w for w in G[u] if w!=v))
            H.add_edge(*(w for w in G[v] if w!=u))
            H = nx.convert_node_labels_to_integers(H,ordering='sorted')
            if not nx.is_connected(H) or known(H,reduced):
                continue
            nred += 1
            for T in candidate_extensions(H):
                ncan += 1
                if known(T,recognized):
                    continue
                if cyclic4(T) and oddness_four(T):
                    parents.append(T)
                    print('New parent',len(parents)-1,'via reduction of',p,'at',edge(u,v),
                          'graph6',nx.to_graph6_bytes(T,header=False).decode().strip(),flush=True)
        print('Expanded',p,'total reductions',nred,'survivors',ncan,'parents',len(parents),flush=True)

scan()
print('Total parent types available for ring inventory:',len(parents))
data = b'\n'.join(nx.to_graph6_bytes(G,header=False).strip() for G in parents)
print('Parent archive:',base64.b85encode(zlib.compress(data,9)).decode())
```
