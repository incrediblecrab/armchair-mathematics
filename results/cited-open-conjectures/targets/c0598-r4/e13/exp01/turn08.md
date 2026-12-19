```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def bm(vs):
    return sum(1<<i for i in set(vs))

# At the THIRD root, label its cycle (p,x,v,y,q,r) = 0,...,5.
# In the original labels this is (s0,5,0,1,2,s1), where s0,s1 were
# the first two rotation replies, possibly fresh. Turn 5 implies at
# EVERY root t has cycle mask 36 and misses that root's rotation reply.
# Thus the first three alternative relays, in order, have masks
# 18 or 50, exactly 9, exactly 36 on this single cycle. All distinct.
# Projecting out discarded cycle vertices is only used for pruning;
# it does not presume they can be consistently reintroduced.
C6 = (0,1,2,4,8,17)
targets = [((2,3,4),0), ((1,2,3),5), ((1,2,4),7), ((0,1,3),8)]

bad = {}
for P in permutations(range(6)):
    if P[0]>P[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(P,P[1:])}
    h = sum(1<<(j*(j-1)//2+i) for i,j in E if j<4)
    a,b = (bm(i for i in range(4) if (i,j) in E) for j in (4,5))
    bad.setdefault((h,int((4,5) in E),a),set()).add(b)

@lru_cache(None)
def quads_end(n):
    ans = []
    for t in combinations(range(n-1),3):
        f = t+(n-1,)
        cells = [0]*16
        for a in range(1<<n):
            cells[sum(((a>>v)&1)<<i for i,v in enumerate(f))] |= 1<<a
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=256)
def bans(G,e):
    n = len(G)
    if n<4:
        return (0,)*(1<<n)
    H = G[:-1]
    shift = 1<<(n-1)
    old = [b|(b<<shift) for b in bans(H,e)]
    B = old+old
    for f,cells in quads_end(n):
        h = sum(((G[b]>>a)&1)<<(j*(j-1)//2+i)
                for j,b in enumerate(f) for i,a in enumerate(f[:j]))
        for a in range(16):
            if (bs:=bad.get((h,e,a))):
                cut = sum(cells[b] for b in bs)
                for m in bits(cells[a]):
                    B[m] |= cut
    return tuple(B)

@lru_cache(maxsize=512)
def good(G):
    if not G:
        return 1
    H,m = G[:-1],G[-1]
    g = good(H)
    return (g & ~bans(H,0)[m]) | ((g & ~bans(H,1)[m])<<(1<<len(H)))

def named(G):
    Z = [(1<<i)|a for i,a in enumerate(G)]
    for i,a in enumerate(G):
        for j in bits(a):
            Z[j] |= 1<<i
    return Z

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
            for j in bits(m):
                A[j] |= 1<<(n+m)
            A[n+m] = m | ((g & ~B[m])<<n) | (1<<(n+m))
        self.rows,self.idx = rowdata(n)
        live = ((1<<n)-1) | (g<<n)
        self.safe = [live & ~(A[a]|A[b]|A[c]) for a,b,c in self.rows]
        self.moves = [tuple({self.idx[tuple(sorted(d))]
                             for d in product(*(bits(Z[c]) for c in C))})
                      for C in self.rows]

    def kernel(self,W,demand):
        while all(W[i] & b for i,b in demand):
            reach = {}
            for w in set(W):
                z = 0
                for j in bits(w):
                    z |= self.A[j]
                reach[w] = z
            rr = [reach[w] for w in W]
            new = W.copy()
            for i,ds in enumerate(self.moves):
                z = W[i]
                if z:
                    for d in ds:
                        z &= rr[d]
                        if not z:
                            break
                new[i] = z
            if new==W:
                return W
            W = new
        return None

def assess(F,deadline):
    n = len(F)
    base = Model(F)
    mask = (1<<n)-1
    S = base.g
    req = [(base.idx[C],1<<r) for C,r in targets]
    W = base.kernel(base.safe,req)
    dr = rowdata(n+1)[1]
    embed = [dr[C] for C in base.rows]
    preq = [(embed[i],b) for i,b in req]
    cache = {}
    hist = []
    while W is not None:
        hist.append((S.bit_count(),sum(w.bit_count() for w in W)))
        newS,newW = S,W.copy()
        for m in bits(S):
            if monotonic()>deadline:
                return "unfinished",hist
            if m not in cache:
                cache[m] = Model(F+(m,))
            P = cache[m]
            allow = ((1<<(n+1))-1) | ((S | (S<<(1<<n)))<<(n+1))
            V = [w & allow for w in P.safe]
            for i,j in enumerate(embed):
                a = W[i]>>n
                lift = (W[i]&mask) | (((a>>m)&1)<<n)
                V[j] &= lift | ((a | (a<<(1<<n)))<<(n+1))
            V = P.kernel(V,preq)
            if V is None:
                newS &= ~(1<<m)
            else:
                bit = 1<<(n+m)
                for i,j in enumerate(embed):
                    if not (V[j]>>n)&1:
                        newW[i] &= ~bit
        newW = base.kernel([w & (mask | (newS<<n)) for w in newW],req)
        if newS==S and newW==W:
            return "fixed",hist
        S,W = newS,newW
    return "excluded",hist

start = monotonic()
assert good(C6).bit_count()==52
counts = Counter()
for a,e,f,h in product((18,50),(0,1),(0,1),(0,1)):
    F = C6+(a,9+(e<<6),36+(f<<6)+(h<<7))
    if any(not (good(F[:i])>>F[i])&1 for i in range(6,9)):
        counts["induced P6"] += 1
        continue
    status,hist = assess(F,start+235)
    counts[status] += 1
    print("gate masks",F[6:],"status",status,"(types, states) by probe pass",hist,
          "seconds",round(monotonic()-start,1),flush=True)
    if status=="unfinished":
        break
print("three-rotation projected cores",dict(counts))
```
