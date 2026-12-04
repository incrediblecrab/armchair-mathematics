```python
from itertools import permutations, combinations, combinations_with_replacement, product
from functools import lru_cache
from time import monotonic

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(vs):
    return sum(1 << v for v in set(vs))

# bad[h,e,a] lists the masks b such that four old vertices inducing h,
# and two further vertices of masks a,b with mutual edge e, induce P6.
bad = {}
for P in permutations(range(6)):
    if P[0] > P[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(P,P[1:])}
    h = sum(1 << (j*(j-1)//2+i) for i,j in E if j<4)
    a,b = (bm(i for i in range(4) if (i,j) in E) for j in (4,5))
    bad.setdefault((h,int((4,5) in E),a),set()).add(b)

@lru_cache(None)
def quads(n):
    ans = []
    for f in combinations(range(n),4):
        cells = [0]*16
        for m in range(1<<n):
            cells[sum(((m>>v)&1)<<j for j,v in enumerate(f))] |= 1<<m
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=24)
def bans(G,e):
    n = len(G)
    B = [0]*(1<<n)
    for f,cells in quads(n):
        h = sum(((G[b]>>a)&1)<<(j*(j-1)//2+i)
                for j,b in enumerate(f) for i,a in enumerate(f[:j]))
        for a in range(16):
            bs = bad.get((h,e,a))
            if bs:
                cut = sum(cells[b] for b in bs)
                for m in bits(cells[a]):
                    B[m] |= cut
    return B

@lru_cache(maxsize=1000)
def good(G):
    if not G:
        return 1
    H,m = G[:-1],G[-1]
    g = good(H)
    return (g & ~bans(H,0)[m]) | ((g & ~bans(H,1)[m]) << (1<<len(H)))

def named(G):
    Z = [(1<<i)|a for i,a in enumerate(G)]
    for i,a in enumerate(G):
        for j in bits(a):
            Z[j] |= 1<<i
    return Z

def replies(G,D,r):
    Z = named(G)
    for s in bits(Z[r] & ~(Z[D[0]]|Z[D[1]]|Z[D[2]])):
        yield G,s
    for m in bits(good(G)):
        if (m>>r)&1 and not (m & bm(D)):
            yield G+(m,),len(G)

@lru_cache(None)
def rowdata(n):
    rows = list(combinations_with_replacement(range(n),3))
    return rows,{C:i for i,C in enumerate(rows)}

class Model:
    def __init__(self,G):
        n = len(G)
        self.n = n
        self.g = g = good(G)
        Z = named(G)
        self.A = A = Z.copy()+[0]*(1<<n)
        B = bans(G,1)
        for m in bits(g):
            for i in bits(m):
                A[i] |= 1<<(n+m)
            A[n+m] = m | ((g & ~B[m])<<n) | (1<<(n+m))
        self.rows,self.idx = rowdata(n)
        self.live = ((1<<n)-1) | (g<<n)
        self.safe = [self.live & ~(A[a]|A[b]|A[c]) for a,b,c in self.rows]
        self.moves = [tuple({self.idx[tuple(sorted(d))]
                             for d in product(*(bits(Z[c]) for c in C))})
                      for C in self.rows]

    def kernel(self,W):
        A = self.A
        while True:
            reach = {}
            for w in set(W):
                z = 0
                for j in bits(w):
                    z |= A[j]
                reach[w] = z
            rr = [reach[w] for w in W]
            new = W.copy()
            for i,ds in enumerate(self.moves):
                z = W[i]
                for d in ds:
                    z &= rr[d]
                    if not z:
                        break
                new[i] = z
            if new==W:
                return W
            W = new

# If anonymous type m occurs ANYWHERE in a hypothetical winning graph,
# name an actual vertex of that type. All three cops can now use it for
# arbitrarily many turns. Its projected robber type must also survive
# with the robber on that particular named vertex, not on a substitute.
# Intersect these necessary tests to a fixed point, propagating deleted
# types/states back into every probe. Different probes need not coexist.
def probe_closure(F,req,deadline):
    n = len(F)
    base = Model(F)
    mask = (1<<n)-1
    S = base.g
    W = base.kernel(base.safe)
    targets = [(base.idx[tuple(sorted(C))],r) for C,r in req]
    cache = {}
    dr = rowdata(n+1)[1]
    embed = [dr[C] for C in base.rows]
    track = []
    def report():
        return (S.bit_count(),sum(w.bit_count() for w in W),
                sum(bool(W[d] & (1<<r)) for d,r in targets))
    while True:
        track.append(report())
        if not all(W[d] & (1<<r) for d,r in targets):
            return "excluded",track
        newS,newW = S,W.copy()
        for m in bits(S):
            if monotonic()>deadline:
                return "unfinished",track
            if m not in cache:
                cache[m] = Model(F+(m,))
            P = cache[m]
            # Exterior masks on F+m have old projection a and extra
            # adjacency bit 0 or 1. Restrict both lifts to the same S.
            allowed = ((1<<(n+1))-1) | ((S | (S<<(1<<n)))<<(n+1))
            V = [w & allowed for w in P.safe]
            for i,j in enumerate(embed):
                a = W[i]>>n
                lift = (W[i]&mask) | (((a>>m)&1)<<n)
                lift |= (a | (a<<(1<<n)))<<(n+1)
                V[j] &= lift
            V = P.kernel(V)
            if any(not (V[embed[i]]>>r)&1 for i,r in targets):
                newS &= ~(1<<m)
            else:
                bit = 1<<(n+m)
                for i,j in enumerate(embed):
                    if not (V[j]>>n)&1:
                        newW[i] &= ~bit
        newW = base.kernel([w & (mask | (newS<<n)) for w in newW])
        if newS==S and newW==W:
            return "fixed",track
        S,W = newS,newW

F0 = (0,1,2,4,8,17)
assert good(F0).bit_count()==52
start = monotonic()
tasks = []
for H,s in replies(F0,(0,1,2),5):
    for J,t in replies(H,(0,1,3),5):
        tasks.append((J,s,t))
assert len(tasks)==8
# Every fixed-point game includes both the original pincer (0,2,4)
# and the rotated pincer (5,1,3), with no restriction on replies.
for J,s,t in tasks:
    roots = [((1,2,3),5),((0,1,2),s),((0,1,3),t)]
    status,tr = probe_closure(J,roots,start+235)
    print("extra masks",J[6:],"q',t",(s,t),status,
          "passes (admissible exterior types, surviving states, demanded positions)",
          tr,"seconds",round(monotonic()-start,1),flush=True)
    if status=="unfinished":
        break
```
