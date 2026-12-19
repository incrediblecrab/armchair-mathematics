```python
import os, tempfile, time
src = r'''
from itertools import combinations_with_replacement, product
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

RIM = tuple((1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6))

def extend(G,t):
    n = len(G)
    return tuple(a | (((t >> i) & 1) << n) for i,a in enumerate(G)) + (t,)

def pathcounts(G):
    out = [0]*6
    def step(v,avail,k):
        out[k-1] += 1
        if k < 6:
            for w in bits(avail & G[v]):
                step(w,avail & ~G[v],k+1)
    for v in range(len(G)):
        step(v,((1<<len(G))-1) ^ (1<<v),1)
    return out

# Each template records exactly the seed edges and exterior-to-seed
# incidences required by one induced path on six distinct vertices.
def templates(G,ext):
    n = len(G)
    positions = [p for p in range(6) if p not in ext]
    ans = set()
    def rec(j,vs,used,allowed):
        if j == len(positions):
            traces = [sum(b for p,b in zip(positions,vs) if abs(p-q)==1)
                      for q in ext]
            ans.add((used,*sorted(traces)))
            return
        cand = allowed
        if j and positions[j]-positions[j-1]==1:
            cand &= G[vs[-1].bit_length()-1]
        elif j:
            cand &= ~G[vs[-1].bit_length()-1]
        for v in bits(cand):
            b = 1<<v
            nxt = allowed & ~b
            if j:
                nxt &= ~G[vs[-1].bit_length()-1]
            rec(j+1,vs+[b],used|b,nxt)
    rec(0,[],0,(1<<n)-1)
    return ans

class Arena:
    def __init__(self,G):
        self.G = G
        n = self.n = len(G)
        full = (1<<n)-1
        bad = {}
        # Reversal symmetry leaves only three positions for one new vertex.
        for i in range(3):
            for m,x in templates(G,(i,)):
                bad.setdefault(m,set()).add(x)
        T = self.T = [t for t in range(1,1<<n) if t&63 and
                      all((m&t) not in xs for m,xs in bad.items())]
        h = len(T)
        allT = (1<<h)-1
        hit = [sum(1<<j for j,t in enumerate(T) if t & (1<<i))
               for i in range(n)]
        @lru_cache(None)
        def bucket(m,x):
            s = allT
            for i in bits(m):
                s &= hit[i] if x & (1<<i) else ~hit[i]
            return s
        pair = set()
        # If both new vertices occur and are adjacent, their slots
        # on the induced path must be consecutive.
        for i in range(3):
            pair.update(templates(G,(i,i+1)))
        outside = [allT]*h
        for m,x,y in pair:
            a,b = bucket(m,x),bucket(m,y)
            if a and b:
                for j in bits(a):
                    outside[j] &= ~b
                if x!=y:
                    for j in bits(b):
                        outside[j] &= ~a
        self.N = [g | (1<<i) | (hit[i]<<n) for i,g in enumerate(G)]
        self.N += [t | ((outside[j] | (1<<j))<<n) for j,t in enumerate(T)]
        self.all = (1<<(n+h))-1
        self.seed = full
        C = self.C = list(combinations_with_replacement(range(n),3))
        ix = {c:j for j,c in enumerate(C)}
        adj = [tuple(bits(g | (1<<i))) for i,g in enumerate(G)]
        self.moves = [tuple(sorted({ix[tuple(sorted(d))]
                          for d in product(*(adj[v] for v in c))})) for c in C]
        self.safe = [self.all & ~(self.N[a]|self.N[b]|self.N[c]) for a,b,c in C]

    def solve(self,allow,history=False):
        S = [s & allow for s in self.safe]
        hist = []
        while True:
            if history:
                hist.append((sum(x.bit_count() for x in S),sum(bool(x) for x in S)))
            if not history and 0 in S:
                return True
            pred = {}
            for x in set(S):
                u = 0
                for j in bits(x):
                    u |= self.N[j]
                pred[x] = u
            p = [pred[x] for x in S]
            D = []
            for x,opts in zip(S,self.moves):
                for i in opts:
                    x &= p[i]
                    if not x:
                        break
                D.append(x)
            if D == S:
                return (0 in S,hist) if history else (0 in S)
            S = D

    def split(self):
        if self.solve(self.all):
            return []
        if not self.solve(self.seed):
            return None
        # First restore, together, types already threatened by a best
        # placement. Then greedily try the remaining types in mask order.
        safe = min(self.safe,key=lambda q:((q&self.seed).bit_count(),q.bit_count(),q))
        kept = self.seed
        omitted = []
        def restore(js):
            nonlocal kept
            if not js:
                return
            m = sum(1<<j for j in js)
            if self.solve(kept|m):
                kept |= m
            elif len(js)==1:
                omitted.append(self.T[js[0]-self.n])
            else:
                k = len(js)//2
                restore(js[:k])
                restore(js[k:])
        ext = self.all ^ self.seed
        restore(list(bits(ext & ~safe)))
        restore(list(bits(ext & safe)))
        return omitted

def orbit_reps(G,omitted):
    import networkx as nx
    H = nx.Graph()
    for i,a in enumerate(G):
        H.add_node(i,rim=(i<6))
        H.add_edges_from((i,j) for j in bits(a) if j<i)
    from networkx.algorithms.isomorphism import GraphMatcher
    autos = list(GraphMatcher(H,H,node_match=lambda a,b:a['rim']==b['rim']).isomorphisms_iter())
    unseen = set(omitted)
    reps = []
    while unseen:
        t = min(unseen)
        reps.append(t)
        unseen -= {sum(1<<p[i] for i in bits(t)) for p in autos}
    return reps
'''
with tempfile.NamedTemporaryFile(mode="w", prefix="domrim_", suffix=".py",
                                 dir=".", delete=False) as f:
    f.write(src)
    print("library", os.path.basename(f.name), flush=True)
exec(src)
start = time.monotonic()
A = Arena(RIM)
# Independent path-enumeration check of every type and every distinct-type edge at the root.
assert A.T == [t for t in range(1,64) if not pathcounts(extend(RIM,t))[-1]]
for i,t in enumerate(A.T):
    for j,u in enumerate(A.T[:i]):
        legal = not pathcounts(extend(extend(RIM,t),u|64))[-1]
        assert legal == bool(A.N[6+i] & (1<<(6+j)))
omit = A.split()
reps = orbit_reps(RIM,omit)
print("root: types, distinct-type edges, placements", len(A.T),
      sum(((row>>6).bit_count()-1) for row in A.N[6:])//2,len(A.C))
print("root seed only / all:", A.solve(A.seed,True), A.solve(A.all,True))
print("omitted, representatives", omit, reps)
for t in reps:
    G = extend(RIM,t)
    B = Arena(G)
    o = B.split()
    print("child", t, "types", len(B.T), "full", B.solve(B.all,True),
          "omitted",o,"reps",None if o is None else orbit_reps(G,o),flush=True)
print("seconds",round(time.monotonic()-start,2))
```
