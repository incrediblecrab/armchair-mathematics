```python
from itertools import combinations, product
from functools import lru_cache
import numpy as np

# Rim 0..5. Two hubs triangulate opposite arcs from 0 to d.
# Optionally flip the hub-hub edge to the chord 0-d. Put a degree-three
# vertex in each of exactly three distinct bounded faces.
def core(d, flip):
    faces = [(i, (i+1) % 6, 6 if i < d else 7) for i in range(6)]
    return faces + ([(0,d,6), (0,d,7)] if flip else [(6,7,0), (6,7,d)])

def neighbors(faces, n):
    N = [set() for _ in range(n)]
    for f in faces:
        for i,j in combinations(f, 2):
            N[i].add(j)
            N[j].add(i)
    return N

def expanded(spec):
    d,flip,guards = spec
    F = core(d,flip)
    return [f for j,f in enumerate(F) if j not in guards] + [
        (u,v,8+i) for i,j in enumerate(guards) for u,v in combinations(F[j],2)]

pop = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
C = np.array(list(product(range(4), repeat=8)), dtype=np.uint8)
G = np.left_shift(np.uint8(1), np.array(list(product(range(4), repeat=3)),
                                         dtype=np.uint8))
gm = [np.zeros(64, dtype=np.uint8) for _ in range(8)]
for a in range(1,8):
    gm[a] = np.bitwise_or.reduce(G[:,[j for j in range(3) if (a>>j)&1]],axis=1)

@lru_cache(None)
def union_ok(req):
    z = np.arange(1 << (4*len(req)), dtype=np.uint32)
    ok = np.ones(z.size, dtype=bool)
    for i,r in enumerate(req):
        ok &= pop[(z >> (4*i)) & 15] >= r
    return ok

def catalog(p, reverse):
    path = list(range(p))[::(-1 if reverse else 1)]
    off = sorted(set(range(8))-set(path))
    # Only quotient a simultaneous permutation of color names on the seam.
    # All four colors remain available off it, even if absent from the seam.
    keep = C[:,path[0]] == 0
    for i in range(1,p):
        keep &= C[:,path[i]] <= 1 + C[:,path[:i]].max(axis=1)
    c = C[keep]
    bits = np.left_shift(np.uint8(1), c)
    words = sum(c[:,u].astype(np.uint32) << (2*i) for i,u in enumerate(path))
    word_id = {int(w): i for i,w in enumerate(np.unique(words))}
    def wordset(ws):
        return sum(1 << word_id[int(w)] for w in ws)
    records = []
    for d,flip in product((2,3), (False,True)):
        faces = core(d,flip)
        N = neighbors(faces,8)
        base = [np.bitwise_or.reduce(bits[:,sorted(n)],axis=1) for n in N]
        rainbow = [pop[np.bitwise_or.reduce(bits[:,list(f)],axis=1)] == 3
                   for f in faces]
        chords = frozenset((i,j) for i,j in combinations(range(p),2)
                           if j>i+1 and path[j] in N[path[i]])
        for guards in combinations(range(8),3):
            inc = [sum(1<<j for j,f in enumerate(guards) if u in faces[f])
                   for u in range(8)]
            deg = [len(N[u]) + inc[u].bit_count() for u in range(8)]
            take = np.logical_and.reduce([rainbow[f] for f in guards])
            for u in off:
                if not inc[u]:
                    take &= pop[base[u]] >= min(3,deg[u])
            idx = np.flatnonzero(take)
            valid = np.ones((len(idx),64), dtype=bool)
            for u in off:
                if inc[u]:
                    valid &= pop[base[u][idx,None] | gm[inc[u]]] >= min(3,deg[u])
            a,b = np.nonzero(valid)
            a = idx[a]
            shift = 4*p
            enc = words[a] << shift
            for i,u in enumerate(path):
                enc |= (base[u][a] | gm[inc[u]][b]).astype(np.uint32) << (4*i)
            enc = np.unique(enc)
            w = enc >> shift
            masks = enc & ((1<<shift)-1)
            keys,starts = np.unique(w,return_index=True)
            rows = {word_id[int(k)]: arr for k,arr in zip(keys,np.split(masks,starts[1:]))}
            full = wordset(np.unique(w[union_ok((3,)*p)[masks]]))
            records.append(((d,flip,guards),chords,tuple(deg[u] for u in path),
                            rows,wordset(keys),full))
    return records

def glue(spec_a,spec_b,p):
    A = expanded(spec_a)
    relabel = lambda u: p-1-u if u<p else 11+u-p
    B = [tuple(relabel(u) for u in f) for f in expanded(spec_b)]
    return A+B

def independent_check(faces,n):
    import networkx as nx
    from pysat.solvers import Solver
    N = neighbors(faces,n)
    g = nx.Graph((u,v) for u in range(n) for v in N[u])
    assert nx.check_planarity(g)[0] and nx.is_biconnected(g)
    incid = {}
    for f in faces:
        for e in combinations(sorted(f),2):
            incid[e] = incid.get(e,0)+1
    assert set(incid.values()) <= {1,2}
    rim = nx.Graph([e for e,k in incid.items() if k==1])
    assert nx.is_connected(rim) and all(t==2 for _,t in rim.degree())
    assert n-g.number_of_edges()+len(faces)==1
    x = lambda u,k: 1+4*u+k
    with Solver(name='g3') as s:
        for u in range(n):
            s.add_clause([x(u,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                s.add_clause([-x(u,j),-x(u,k)])
            for small in combinations(range(4),min(3,len(N[u]))-1):
                s.add_clause([x(v,k) for v in N[u] for k in range(4) if k not in small])
        if not s.solve():
            return "UNSAT: zero unrestricted colorings"
        model = set(s.get_model())
        c = [next(k for k in range(4) if x(u,k) in model) for u in range(n)]
        assert all(len({c[v] for v in N[u]}) >= min(3,len(N[u])) for u in range(n))
        return ''.join(map(str,c))

def matches(A,B,p,all_words=False):
    _,_,da,ra,wa,fa = A
    _,_,db,rb,wb,fb = B
    sure = (fa & wb) | (fb & wa)
    if sure and not all_words:
        return True
    left = (wa & wb) & ~sure
    req = tuple(min(3,da[i]+db[i]-(1 if i in (0,p-1) else 2)) for i in range(p))
    ok = union_ok(req)
    while left:
        bit = left & -left
        left ^= bit
        k = bit.bit_length()-1
        L,R = ra[k],rb[k]
        if len(L)>len(R):
            L,R = R,L
        if any(ok[x | R].any() for x in L):
            if not all_words:
                return True
            sure |= bit
    return sure.bit_count() if all_words else False

for p in (3,4,5):
    A = catalog(p,False)
    B = catalog(p,True)
    tested = excluded = needs_union = 0
    smallest = None
    for a in A:
        for b in B:
            if a[1] & b[1]:
                excluded += 1
                continue
            tested += 1
            lb = ((a[5]&b[4]) | (b[5]&a[4])).bit_count()
            if smallest is None or lb < smallest[0]:
                smallest = (lb,a,b)
            if not lb:
                needs_union += 1
                if not matches(a,b,p):
                    F = glue(a[0],b[0],p)
                    print("EMPTY JOIN",p,a[0],b[0],"bounded faces",F,
                          "independent check",independent_check(F,22-p),flush=True)
                    raise SystemExit
    lb,a,b = smallest
    print(dict(path_vertices=p, glued_order=22-p, sides_per_orientation=len(A),
               ordered_pairs_passed=tested, common_chord_exclusions=excluded,
               needed_two_side_mask_check=needs_union,
               min_single_side_sufficient_word_count=lb,
               example=(a[0],b[0]), exact_feasible_seam_types=matches(a,b,p,True),
               independent_example_coloring=independent_check(glue(a[0],b[0],p),22-p)),
          flush=True)
```
