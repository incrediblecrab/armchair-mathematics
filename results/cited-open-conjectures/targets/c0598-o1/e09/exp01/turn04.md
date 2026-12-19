```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from functools import reduce
from operator import or_
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(vs):
    return sum(1 << v for v in vs)

rim = tuple(mask(((i-1)%6, (i+1)%6)) for i in range(6))
def add(G,t):
    return tuple(a | (((t >> i) & 1) << len(G)) for i,a in enumerate(G)) + (t,)

# Independent P6 oracle: enumerate all 360 labelled six-vertex path graphs.
def induced_code(G,I):
    return sum(((G[v] >> w) & 1) << j
               for j,(v,w) in enumerate(combinations(I,2)))

bad1, bad2 = defaultdict(set), defaultdict(set)
path_codes = set()
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    g = [0]*6
    for v,w in zip(p,p[1:]):
        g[v] |= 1<<w
        g[w] |= 1<<v
    path_codes.add(induced_code(g,range(6)))
    bad1[induced_code(g,range(5))].add(g[5])
    if g[4] & 32:
        bad2[induced_code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(path_codes)==360

def expand(I,x):
    return mask(I[i] for i in bits(x))

def classes(I,hits,univ):
    cells = [univ]
    for v in I:
        cells = [c & ~hits[v] for c in cells] + [c & hits[v] for c in cells]
    return cells

class Check:
    def __init__(self,G,candidates):
        self.G = G
        n = len(G)
        for I in combinations(range(n),6):
            assert induced_code(G,I) not in path_codes
        candidates = sorted(set(candidates))
        assert all(t&63 and t < (1<<n) for t in candidates)
        def hits(T):
            return [mask(j for j,t in enumerate(T) if t & (1<<v)) for v in range(n)]
        hit = hits(candidates)
        good = (1<<len(candidates))-1
        for I in combinations(range(n),5):
            F = bad1.get(induced_code(G,I))
            if F:
                cells = classes(I,hit,good)
                for x in F:
                    good &= ~cells[x]
        T = self.T = [candidates[j] for j in bits(good)]
        hit = hits(T)
        tail = (1<<len(T))-1
        forbidden = [0]*len(T)
        for I in combinations(range(n),4):
            F = bad2.get(induced_code(G,I))
            if F:
                cells = classes(I,hit,tail)
                for x,y in F:
                    if cells[y]:
                        for j in bits(cells[x]):
                            forbidden[j] |= cells[y]
        self.seed = (1<<n)-1
        self.U = (1<<(n+len(T)))-1
        self.N = [(1<<i) | g | (h<<n) for i,(g,h) in enumerate(zip(G,hit))]
        self.N += [t | (((tail & ~f) | (1<<j))<<n) for j,(t,f) in enumerate(zip(T,forbidden))]
        C = self.C = list(combinations_with_replacement(range(n),3))
        ix = {c:j for j,c in enumerate(C)}
        self.attack = [self.N[a]|self.N[b]|self.N[c] for a,b,c in C]
        neigh = [list(bits(g | (1<<i))) for i,g in enumerate(G)]
        self.moves = [sorted({ix[tuple(sorted(d))] for d in product(*(neigh[v] for v in c))})
                      for c in C]

    # Dual attractor: a cop move wins if all allowed robber replies are won.
    # Return the first entirely won initial placement, and its round.
    def win(self,A):
        W = [x&A for x in self.attack]
        rnd = 0
        while A not in W:
            trap = {}
            for x in set(W):
                escapes = 0
                for j in bits(A^x):
                    escapes |= self.N[j]
                    if escapes & A == A:
                        break
                trap[x] = A & ~escapes
            p = [trap[x] for x in W]
            D = W.copy()
            for j,opts in enumerate(self.moves):
                z = D[j]
                for i in opts:
                    z |= p[i]
                    if z==A:
                        break
                D[j] = z
            if W==D:
                return None
            W = D
            rnd += 1
        return rnd,self.C[W.index(A)]

    def split(self):
        leaf = self.win(self.U)
        if leaf is not None:
            return [],leaf
        if self.win(self.seed) is None:
            return None,None
        n = len(self.G)
        safe = min((self.U^a for a in self.attack),
                   key=lambda q:((q&self.seed).bit_count(),q.bit_count(),q))
        kept = self.seed
        omitted = []
        # Individual greedy restoration, without batching.
        for j in (*bits((self.U^self.seed)&~safe), *bits((self.U^self.seed)&safe)):
            if self.win(kept|(1<<j)) is None:
                omitted.append(self.T[j-n])
            else:
                kept |= 1<<j
        return omitted,self.win(kept)

def automorphisms(G,T):
    H = nx.Graph()
    H.add_nodes_from((v,{'rim':v<6}) for v in range(len(G)))
    H.add_edges_from((v,w) for v,g in enumerate(G) for w in bits(g) if v<w)
    gm = nx.algorithms.isomorphism.GraphMatcher(H,H,node_match=lambda a,b:a==b)
    out = []
    for p in gm.isomorphisms_iter():
        d = {t:mask(p[v] for v in bits(t)) for t in T}
        if set(d.values())==T:
            out.append(d)
    return out

front = [((),rim,tuple(range(1,64)))]
stats = Counter()
by_depth = []
while front:
    nxt = []
    closed = 0
    for seq,G,cand in front:
        A = Check(G,cand)
        omitted,witness = A.split()
        if omitted is None:
            print("SEED SURVIVES",seq,G,flush=True)
            raise SystemExit
        stats[bool(omitted),witness[0]] += 1
        if not omitted:
            closed += 1
            print("LEAF",seq,"types",len(A.T),"round,placement",witness,flush=True)
            continue
        remaining = set(A.T)
        group = automorphisms(G,remaining)
        todo = set(omitted)
        reps = []
        while todo:
            t = min(todo)
            orbit = {d[t] for d in group}
            assert orbit <= remaining
            reps.append(t)
            b = 1<<len(G)
            nxt.append((seq+(t,),add(G,t),remaining | {x|b for x in remaining}))
            remaining -= orbit
            todo -= orbit
        print("SPLIT",seq,"omit",omitted,"reps",reps,"round,placement",witness,flush=True)
    by_depth.append((len(front),closed,len(nxt)))
    front = nxt
print("COMPLETE: depth (tested,closed,children)",by_depth,
      "certificate rounds (split?,round):count",sorted(stats.items()))
```
