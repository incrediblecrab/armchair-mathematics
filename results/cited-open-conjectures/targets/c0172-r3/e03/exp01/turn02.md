```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, namedtuple
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Put degree-two ears at BOTH ends of BOTH marked paths. At each end
# neither side can suffice: the shared path neighbor and the two private
# neighbors must receive three distinct colors.
@lru_cache(None)
def bases(m):
    # All six-vertex disks with fixed rim 0,...,m-1, up to interior relabeling.
    rim = {tuple(sorted((i, (i+1) % m))) for i in range(m)}
    extra = sorted(set(combinations(range(6), 2)) - rim)
    found = set()
    for edges in combinations(extra, 15-2*m):
        g = nx.Graph()
        g.add_nodes_from(range(7))
        g.add_edges_from(rim | set(edges))
        g.add_edges_from((6, i) for i in range(m))
        planar, emb = nx.check_planarity(g)
        if not planar:
            continue
        seen, faces, link = set(), [], set()
        for u in emb:
            for v in emb[u]:
                if (u,v) in seen:
                    continue
                f = emb.traverse_face(u,v,seen)
                assert len(f) == 3
                if 6 in f:
                    link.add(tuple(sorted(set(f)-{6})))
                else:
                    faces.append(f)
        if link != rim:
            continue
        forms = []
        for perm in permutations(range(m,6)):
            lab = tuple(range(m)) + perm
            forms.append(tuple(sorted(tuple(sorted(lab[v] for v in f)) for f in faces)))
        found.add(min(forms))
    return sorted(found)

def adj(faces,n):
    N = [set() for _ in range(n)]
    for f in faces:
        for i,j in combinations(f,2):
            N[i].add(j)
            N[j].add(i)
    return N

def pathof(p):
    return [6, *range(p-2), 7]

def ears(m,p):
    return [(6,m-1,0), (7,p-3,p-2)]

def sidefaces(spec,p):
    m,F,S = spec
    return (ears(m,p) + [f for j,f in enumerate(F) if j not in S] +
            [(u,v,8+i) for i,j in enumerate(S) for u,v in combinations(F[j],2)])

C = np.array(list(product(range(4),repeat=8)),dtype=np.uint8)
G = 1 << np.array(list(product(range(4),repeat=3)),dtype=np.uint8)
GM = [np.zeros(64,dtype=np.uint8)] + [
    np.bitwise_or.reduce(G[:,[j for j in range(3) if t & (1<<j)]],axis=1)
    for t in range(1,8)]
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
col = np.array([max(0,i.bit_length()-1) for i in range(16)],dtype=np.uint32)
cross = [sum(1<<(4*i+j) for i,j in product(range(4),repeat=2)
             if i != t//4 and j != t%4) for t in range(16)]

def tokenbits(toks):
    own = partner = 0
    for t in np.unique(toks).tolist():
        own |= 1<<t
        partner |= cross[t%16] << (t-t%16)
    return own,partner

Side = namedtuple('Side','spec chords rows any strong xany xstrong')

def catalog(p):
    P = pathof(p)
    off = sorted(set(range(8))-set(P))
    keep = C[:,P[0]] == 0
    for i in range(1,p):
        keep &= C[:,P[i]] <= 1 + C[:,P[:i]].max(axis=1)
    c = C[keep]
    cb = np.left_shift(np.uint8(1),c)
    words,wid = np.unique(c[:,P],axis=0,return_inverse=True)
    wid = wid.reshape(-1).astype(np.uint32)
    shift = 4*p
    sides = []
    for m in range(max(3,p-1),7):
        for F in bases(m):
            N = adj(list(F)+ears(m,p),8)
            base = [np.bitwise_or.reduce(cb[:,sorted(n)],axis=1) for n in N]
            rain = [pop[np.bitwise_or.reduce(cb[:,f],axis=1)] == 3 for f in F]
            chord = sum(1<<(i*p+j) for i,j in combinations(range(p),2)
                        if j>i+1 and P[j] in N[P[i]])
            for S in combinations(range(len(F)),3):
                inc = [sum(1<<j for j,f in enumerate(S) if u in F[f]) for u in range(8)]
                take = np.logical_and.reduce([rain[f] for f in S])
                for u in off:
                    if not inc[u]:
                        take &= pop[base[u]] >= min(3,len(N[u]))
                idx = np.flatnonzero(take)
                good = np.ones((len(idx),64),dtype=bool)
                for u in off:
                    if inc[u]:
                        good &= pop[base[u][idx,None] | GM[inc[u]]] >= min(
                            3,len(N[u])+inc[u].bit_count())
                a,b = np.nonzero(good)
                a = idx[a]
                enc = wid[a] << shift
                for i,u in enumerate(P):
                    enc |= (base[u][a] | GM[inc[u]][b]).astype(np.uint32) << (4*i)
                enc = np.unique(enc)  # exact joint table before join-specific filtering
                w = enc >> shift
                z = enc & ((1<<shift)-1)
                L,R = z&15, z>>(shift-4)
                usable = (pop[L]==2) & (pop[R]==2)
                w,z,L,R = w[usable],z[usable],L[usable],R[usable]
                lt = col[L ^ (1<<words[w,1])]
                rt = col[R ^ (1<<words[w,-2])]
                tok = 16*w + 4*lt + rt
                strong = np.ones(len(w),dtype=bool)
                for i in range(1,p-1):
                    strong &= pop[(z>>(4*i))&15] >= 3
                anyt,xany = tokenbits(tok)
                st,xst = tokenbits(tok[strong])
                keys,starts = np.unique(w,return_index=True)
                rows = dict(zip(keys.tolist(),np.split(z,starts[1:])))
                sides.append(Side((m,F,S),chord,rows,anyt,st,xany,xst))
    return sides

def feasible(a,b,ok,first=False):
    count = 0
    for k in a.rows.keys() & b.rows.keys():
        L,R = a.rows[k],b.rows[k]
        if len(L)>len(R):
            L,R = R,L
        if any(ok[x|R].any() for x in L):
            if first:
                return True
            count += 1
    return count

def independent(a,b,p):
    # Reflect the second embedded disk; its boundary orientation follows
    # the reverse of P. Equal displayed positions are the identified vertices.
    P = pathof(p)
    lab = {v:v for v in P}
    lab.update({v:11+i for i,v in enumerate(sorted(set(range(11))-set(P)))})
    F = sidefaces(a.spec,p) + [tuple(lab[v] for v in f) for f in sidefaces(b.spec,p)]
    n = 22-p
    N = adj(F,n)
    g = nx.Graph((v,u) for v in range(n) for u in N[v])
    mult = Counter(e for f in F for e in combinations(sorted(f),2))
    rim = nx.Graph([e for e,d in mult.items() if d==1])
    assert set(mult.values())=={1,2} and nx.is_connected(rim)
    assert all(d==2 for v,d in rim.degree()) and nx.check_planarity(g)[0]
    assert n-len(mult)+len(F)==1 and nx.is_biconnected(g)
    x = lambda v,k: 1+4*v+k
    with Solver(name='g3') as sol:
        for v in range(n):
            sol.add_clause([x(v,k) for k in range(4)])
            for j,k in combinations(range(4),2):
                sol.add_clause([-x(v,j),-x(v,k)])
            for T in combinations(range(4),min(3,len(N[v]))-1):
                sol.add_clause([x(u,k) for u in N[v] for k in range(4) if k not in T])
        if not sol.solve():
            return dict(unrestricted_count=0,bounded_faces=F)
        model = set(sol.get_model())
        c = [next(k for k in range(4) if x(v,k) in model) for v in range(n)]
        assert all(len({c[u] for u in N[v]})>=min(3,len(N[v])) for v in range(n))
        return ''.join(map(str,c))

print("six-vertex base counts by fixed rim length:",
      {m:len(bases(m)) for m in range(3,7)},flush=True)
for p in (3,4,5):
    A = catalog(p)
    z = np.arange(1<<(4*p),dtype=np.uint32)
    ok = np.ones(len(z),dtype=bool)
    # Ends have glued degree three. An internal seam vertex of glued
    # degree two would force the same predecessor-successor chord on both sides.
    for i in range(p):
        ok &= pop[(z>>(4*i))&15]>=3
    passed = excluded = split = 0
    best = None
    for i,a in enumerate(A):
        for j in range(i+1):
            b = A[j]
            if a.chords & b.chords:
                excluded += 1
                continue
            easy = (a.strong & b.xany) | (a.any & b.xstrong)
            if not easy:
                split += 1
                if not feasible(a,b,ok,True):
                    print("EMPTY",p,a.spec,b.spec,independent(a,b,p),flush=True)
                    raise SystemExit
            passed += 1
            q = easy.bit_count()
            if best is None or q<best[0]:
                best = (q,a,b)
    q,a,b = best
    print(dict(path_vertices=p,glued_order=22-p,sides=len(A),
               unordered_aligned_pairs_passed=passed,shared_chord_exclusions=excluded,
               required_split_credit_even_on_path_interior=split,
               example=(a.spec,b.spec),example_feasible_seam_types=feasible(a,b,ok),
               independent_coloring=independent(a,b,p)),flush=True)
```
