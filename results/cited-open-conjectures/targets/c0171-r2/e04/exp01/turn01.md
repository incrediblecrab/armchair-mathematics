```python
from pathlib import Path
from tempfile import mkdtemp

engine = Path(mkdtemp(prefix="randic-kernel-")) / "search.py"
engine.write_text(r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial, isqrt
import networkx as nx

def canonical(A):
    n = len(A)
    def visit(P):
        while True:
            masks = [sum(1 << v for v in cell) for cell in P]
            T = []
            for cell in P:
                groups = {}
                for v in cell:
                    key = tuple((A[v] & mask).bit_count() for mask in masks)
                    groups.setdefault(key, []).append(v)
                T.extend(tuple(groups[key]) for key in sorted(groups))
            if len(T) == len(P):
                break
            P = T
        if len(P) == n:
            order = [cell[0] for cell in P]
            return tuple(sum(((A[u] >> v) & 1) << j for j,v in enumerate(order))
                         for u in order)
        _, i = min((len(cell), i) for i,cell in enumerate(P) if len(cell) > 1)
        cell = P[i]
        reps, answers = [], []
        for u in cell:
            if any(not ((A[u] ^ A[v]) & ~((1 << u) | (1 << v))) for v in reps):
                continue
            reps.append(u)
            answers.append(visit(P[:i] + [(u,), tuple(v for v in cell if v != u)] + P[i+1:]))
        return min(answers)
    return visit([tuple(range(n))])

def backbones(m):
    # All simple direct branch graphs, including disconnected ones.
    atlas = nx.graph_atlas_g()
    prev = []
    for b in range(1, 2*m//3 + 1):
        if b <= 7:
            cur = [tuple(sum(1 << v for v in G[u]) for u in range(b))
                   for G in atlas if len(G) == b and G.number_of_edges() <= m
                   and sum(max(3,d) for _,d in G.degree()) <= 2*m]
        else:
            cur = set()
            for A in prev:
                deg = tuple(x.bit_count() for x in A)
                j = sum(deg)//2
                # Delete a minimum-degree vertex for the inverse construction.
                for k in range(min(2*m//b, m-j, b-1)+1):
                    for N in combinations(range(b-1), k):
                        mask = sum(1 << v for v in N)
                        ds = [d + ((mask >> i) & 1) for i,d in enumerate(deg)]
                        if min(ds) < k or max(3,k) + sum(max(3,d) for d in ds) > 2*m:
                            continue
                        B = tuple(a | (((mask >> i) & 1) << (b-1)) for i,a in enumerate(A))
                        cur.add(canonical(B + (mask,)))
        yield b, cur
        prev = cur

def allocations(cap, total):
    if not cap:
        if total == 0:
            yield ()
        return
    for x in range(max(0,total-sum(cap[1:])), min(total,cap[0])+1):
        for y in allocations(cap[1:], total-x):
            yield (x,) + y

def pairings(res, start=(0,0)):
    # Unlabelled parallel subdivided chains; loops use two stubs.
    if not any(res):
        yield ()
        return
    i = next(i for i,x in enumerate(res) if x)
    for j in range(max(i, start[1] if i == start[0] else i), len(res)):
        if res[j] <= (i == j):
            continue
        r = list(res)
        r[i] -= 1
        r[j] -= 1
        for tail in pairings(r, (i,j)):
            yield ((i,j),) + tail

def eccentricities(A):
    full = (1 << len(A))-1
    out = []
    for v in range(len(A)):
        front = seen = 1 << v
        e = 0
        while seen != full:
            reached = 0
            while front:
                bit = front & -front
                front ^= bit
                reached |= A[bit.bit_length()-1]
            front = reached & ~seen
            assert front, "disconnected expansion"
            seen |= front
            e += 1
        out.append(e)
    return tuple(out)

def run(m):
    assert m >= 12
    F = factorial(2*m)**2
    Q = F * 10**12
    W = [0] + [isqrt((Q*Q)//k) for k in range(1,(2*m)**2+1)]
    H = [isqrt(2*d*Q*Q) for d in range(2*m+1)]
    counts = Counter()
    best = None
    bestvec = None

    @lru_cache(None)
    def radical(k):
        a = max(i for i in range(1,isqrt(k)+1) if k % (i*i) == 0)
        s = k//(a*a)
        assert F % (a*s) == 0
        return s, F//(a*s)

    def sign(vec):
        terms = [(s,c) for s,c in vec.items() if c]
        if not terms:
            return 0
        t = 10**12
        while True:
            lo = hi = 0
            for s,c in terms:
                x = isqrt(s*t*t)
                y = x + (x*x != s*t*t)
                lo += c*(x if c>0 else y)
                hi += c*(y if c>0 else x)
            if lo > 0: return 1
            if hi < 0: return -1
            t *= t

    def degree_vectors(base, budget, limit):
        def rec(i,left,score,acc):
            if i == len(base):
                yield tuple(acc)
                return
            for extra in range(left+1):
                d = base[i]+extra
                new = score + H[d]-H[base[i]]
                if new >= limit: break
                yield from rec(i+1,left-extra,new,acc+[d])
        yield from rec(0,budget,sum(H[d] for d in base),[])

    def stabilizer(vec, group):
        out = []
        for g in group:
            y = tuple(vec[i] for i in g)
            if y < vec: return ()
            if y == vec: out.append(g)
        return out

    def image(pair,g):
        i,j = pair
        if j == -1: return (g[i],-1)
        return tuple(sorted((g[i],g[j])))

    for b, graphs in backbones(m):
        for D in graphs:
            deg = tuple(a.bit_count() for a in D)
            base = tuple(max(3,x) for x in deg)
            E = tuple((i,j) for i in range(b) for j in range(i+1,b) if D[i] >> j & 1)
            j = len(E)
            G = nx.Graph()
            G.add_nodes_from(range(b))
            G.add_edges_from(E)
            comp = nx.number_connected_components(G)
            h = j-b+comp
            limit = (h+1+2*b)*Q
            counts["direct_branch_graphs"] += 1
            if sum(H[d] for d in base) >= limit: continue
            # At h=0 the filter permits only one branch of degree <=4
            # or two branches both of degree 3; neither can supply 12 edges.
            if h == 0: continue
            autos = None
            for d in degree_vectors(base,2*m-sum(base),limit):
                p = 2*m-sum(d)
                if p > m-j: continue
                z = sum(H[x] for x in d)
                if z+b > limit:
                    # Exact fallback for a nearly integral sum of square roots.
                    vec = Counter({1: -(h+1+2*b)*F})
                    for x in d:
                        s,w = radical(2*x)
                        vec[s] += 2*x*w
                    if sign(vec) >= 0: continue
                if autos is None:
                    autos = [tuple(g[i] for i in range(b))
                             for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
                gd = stabilizer(d,autos)
                if not gd: continue
                counts["h_pass_degree_orbits"] += 1
                residual = tuple(x-y for x,y in zip(d,deg))
                for L in range(p+1):
                    for l in allocations(residual,L):
                        gl = stabilizer(l,gd)
                        if not gl: continue
                        rem = tuple(x-y for x,y in zip(residual,l))
                        # Formal length 2 for every subdivided chain; S is
                        # unchanged by extra (2,2) edges, including on loops.
                        weights = Counter(d[u]*d[v] for u,v in E)
                        for i in range(b):
                            weights[2*d[i]] += rem[i]
                            weights[d[i]] += l[i]
                        weights[2] += p-L
                        target = b+p+comp+1-L
                        lo = 2*sum(v*W[k] for k,v in weights.items())
                        if lo >= target*Q: continue
                        if lo + 2*sum(weights.values()) > target*Q:
                            vec = Counter({1: -target*F})
                            for k,v in weights.items():
                                s,w = radical(k)
                                vec[s] += 2*v*w
                            if sign(vec) >= 0: continue
                        for shortable in allocations(rem,p-L):
                            gs = stabilizer(shortable,gl)
                            if not gs: continue
                            stubs = tuple(x-y for x,y in zip(rem,shortable))
                            for sub in pairings(stubs):
                                gg = []
                                for g in gs:
                                    new = tuple(sorted(image(e,g) for e in sub))
                                    if new < sub: break
                                    if new == sub: gg.append(g)
                                else:
                                    K = G.copy()
                                    K.add_edges_from(sub)
                                    if not nx.is_connected(K): continue
                                    counts["surviving_direct_set_orbits"] += 1
                                    bundles = Counter(sub)
                                    for i,x in enumerate(shortable):
                                        if x: bundles[i,-1] = x
                                    keys = sorted(bundles)
                                    perms = [tuple(keys.index(image(k,g)) for k in keys) for g in gg]
                                    for par in product(*(range(bundles[k]+1) for k in keys)):
                                        if any(tuple(par[i] for i in perm) < par for perm in perms):
                                            continue
                                        chains = [(u,v,1) for u,v in E]
                                        chains += [(i,-1,1) for i,x in enumerate(l) for _ in range(x)]
                                        for (u,v),long in zip(keys,par):
                                            length = 3 if u == v else 2
                                            chains += [(u,v,length)]*(bundles[u,v]-long)
                                            chains += [(u,v,length+1)]*long
                                        A = [0]*b
                                        edges = []
                                        for u,v,length in chains:
                                            if v == -1:
                                                v = len(A); A.append(0)
                                            path = [u] + list(range(len(A),len(A)+length-1)) + [v]
                                            A.extend([0]*(length-1))
                                            for a,c in zip(path,path[1:]):
                                                assert a != c and not A[a] >> c & 1
                                                A[a] |= 1 << c; A[c] |= 1 << a
                                                edges.append((a,c))
                                        ecc = eccentricities(A)
                                        rad = min(ecc)
                                        assert len(A)-2*rad >= m-b-h-1
                                        dv = [a.bit_count() for a in A]
                                        assert tuple(dv[:b]) == d
                                        pairs = Counter(tuple(sorted((dv[u],dv[v]))) for u,v in edges)
                                        vec = Counter({1:-rad*F})
                                        for (a,c),num in pairs.items():
                                            sf,w = radical(a*c)
                                            vec[sf] += num*w
                                        counts["parity_orbits"] += 1
                                        if sign(vec) < 0:
                                            print("STRICT HIT",m,chains,edges,ecc,sorted(pairs.items()),flush=True)
                                            return
                                        if bestvec is None or sign(vec - bestvec if False else
                                                {k:vec[k]-bestvec[k] for k in vec.keys()|bestvec.keys()}) < 0:
                                            bestvec = vec
                                            best = dict(b=b,p=p,c=m-b-p+1,h=h,chains=chains,
                                                        edges=edges,ecc=ecc,pairs=sorted(pairs.items()))
        print("finished branch count",b,"at m",m,"parity orbits so far",counts["parity_orbits"],flush=True)
    print("EXHAUSTED",m,dict(counts),flush=True)
    print("CLOSEST SURVIVOR",best,flush=True)
''')
print("Reusable engine:", engine, flush=True)
import runpy
runpy.run_path(str(engine))["run"](12)
```
