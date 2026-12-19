```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bm(vs):
    return sum(1<<v for v in set(vs))

bad = {}
for P in permutations(range(6)):
    if P[0] > P[-1]:
        continue
    E = {tuple(sorted(ab)) for ab in zip(P,P[1:])}
    h = sum(1<<(j*(j-1)//2+i) for i,j in E if j<4)
    a,b = (bm(i for i in range(4) if (i,j) in E) for j in (4,5))
    bad.setdefault((h,int((4,5) in E),a),set()).add(b)

@lru_cache(None)
def quads_end(n):
    U = (1<<(1<<n))-1
    cols = [(U//((1<<(2<<i))-1))*(((1<<(1<<i))-1)<<(1<<i)) for i in range(n)]
    ans = []
    for t in combinations(range(n-1),3):
        f = t+(n-1,)
        cells = [U]
        for j in f:
            cells = [c & ~cols[j] for c in cells]+[c & cols[j] for c in cells]
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=240)
def bans(G,e):
    n = len(G)
    if n<4:
        return (0,)*(1<<n)
    sh = 1<<(n-1)
    old = [z|(z<<sh) for z in bans(G[:-1],e)]
    B = old+old
    for f,cs in quads_end(n):
        h = sum(((G[b]>>a)&1)<<(j*(j-1)//2+i)
                for j,b in enumerate(f) for i,a in enumerate(f[:j]))
        for a in range(16):
            if (bs:=bad.get((h,e,a))):
                cut = sum(cs[b] for b in bs)
                for m in bits(cs[a]):
                    B[m] |= cut
    return tuple(B)

@lru_cache(maxsize=1000)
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

@lru_cache(maxsize=10000)
def destinations(n,a,b,c):
    idx = rowdata(n)[1]
    return tuple({idx[tuple(sorted(d))] for d in product(bits(a),bits(b),bits(c))})

class Model:
    def __init__(self,G):
        n = len(G)
        Z = named(G)
        g = good(G)
        self.A = A = Z.copy()+[0]*(1<<n)
        B = bans(G,1)
        for a in bits(g):
            for j in bits(a):
                A[j] |= 1<<(n+a)
            A[n+a] = a | ((g & ~B[a])<<n) | (1<<(n+a))
        rows,self.idx = rowdata(n)
        U = ((1<<n)-1) | (g<<n)
        self.safe = [U & ~(A[a]|A[b]|A[c]) for a,b,c in rows]
        self.moves = [destinations(n,Z[a],Z[b],Z[c]) for a,b,c in rows]

    def kernel(self,W,req):
        while all(W[i] & b for i,b in req):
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

# All eight first joint relay histories either failed in turn 5 or contain
# this same named core. No assumption of later reuse of cycle vertices.
F = (0,1,2,4,8,17,36)
n = len(F)
T = 1<<n
lo = T-1
block = (1<<T)-1
roots = [((1,2,3),5),((0,1,3),6)]
U = good(F)
types = list(bits(U))
single = {a:Model(F+(a,)) for a in types}
rows,idx = rowdata(n+1)
pairidx = rowdata(n+2)[1]
req = [(idx[C],1<<r) for C,r in roots]
preq = [(pairidx[C],1<<r) for C,r in roots]
emb = [[pairidx[tuple(sorted((n+side if v==n else v) for v in C))]
        for C in rows] for side in (0,1)]
sup = {a:good(F+(a,)) for a in types}
W = {a:single[a].kernel(single[a].safe,req) for a in types}
live = [a for a in types if W[a] is not None]
stride = ((n+1)+(1<<(n+1))+7)//8
def pack(ws):
    return int.from_bytes(b''.join(w.to_bytes(stride,'little') for w in ws),'little')
def unpack(z):
    raw = z.to_bytes(stride*len(rows),'little')
    return [int.from_bytes(raw[i:i+stride],'little') for i in range(0,len(raw),stride)]

def lift_masks(z,side):
    if not side:
        return z | (z<<(2*T))
    a,b = z&block,z>>T
    return a | (a<<T) | (b<<(2*T)) | (b<<(3*T))

def lift(w,side,other):
    return ((w&lo) | (((w>>n)&1)<<(n+side)) |
            (((w>>(n+1+other))&1)<<(n+1-side)) |
            (lift_masks(w>>(n+1),side)<<(n+2)))

def project(w,side,other):
    z = w>>(n+2)
    if not side:
        z = (z | (z>>(2*T))) & ((1<<(2*T))-1)
    else:
        z = ((z|(z>>T)) & block) | ((((z>>(2*T))|(z>>(3*T))) & block)<<T)
    return ((w&lo) | (((w>>(n+side))&1)<<n) |
            (((w>>(n+1-side))&1)<<(n+1+other)) | (z<<(n+1)))

# Assert both lift/projection maps against the literal interpretation of
# every robber position, including the newly named vertices and twins.
for side in (0,1):
    for other in (0,36,164):
        for j in range((n+2)+(1<<(n+2))):
            if j<n:
                i=j
            elif j==n+side:
                i=n
            elif j==n+1-side:
                i=n+1+other
            else:
                z=j-(n+2)
                i=n+1+(z&lo)+(((z>>(n+side))&1)<<n)
            assert project(1<<j,side,other)==1<<i and lift(1<<i,side,other)&(1<<j)

base = Model(F)
breq = [(base.idx[C],1<<r) for C,r in roots]
start = monotonic()
deadline = start+232
for iteration in range(1,20):
    obligations = {}
    newS = dict.fromkeys(live,0)
    newW = {a:[w & ((1<<(n+1))-1) for w in W[a]] for a in live}
    for a in live:
        M = single[a]
        obligations[a] = {(d,r):0 for C,r in roots for d in M.moves[idx[C]]
                          if not W[a][d] & M.A[r] & ((1<<(n+1))-1)}
    stats = Counter()
    complete = True
    for j,a in enumerate(live):
        if not complete:
            break
        for b in live[j:]:
            if monotonic()>deadline:
                complete = False
                break
            for e in (0,1):
                ma,mb = a+(e<<n), b+(e<<n)
                if not ((sup[a]>>mb)&1 and (sup[b]>>ma)&1):
                    continue
                stats["pair graphs"] += 1
                P = Model(F+(a,mb))
                allow = ((1<<(n+2))-1) | (
                    (lift_masks(sup[a],0) & lift_masks(sup[b],1))<<(n+2))
                V = [w & allow for w in P.safe]
                for side,m,other in [(0,a,mb),(1,b,ma)]:
                    for k,i in enumerate(emb[side]):
                        V[i] &= lift(W[m][k],side,other)
                V = P.kernel(V,preq)
                if V is None:
                    continue
                stats["joint kernels"] += 1
                for side,m,other in [(0,a,mb),(1,b,ma)]:
                    if side and a==b:
                        continue
                    newS[m] |= 1<<other
                    bit = 1<<(n+1+other)
                    named_other = 1<<(n+1-side)
                    for k,i in enumerate(emb[side]):
                        if V[i] & named_other:
                            newW[m][k] |= bit
                    hits = [(d,r) for d,r in obligations[m] if (other>>r)&1
                            and V[emb[side][d]] & named_other]
                    if hits:
                        z = pack(project(V[i],side,other) for i in emb[side])
                        for key in hits:
                            obligations[m][key] |= z
    if not complete:
        print("partial pair sweep",iteration,dict(stats),"; no exclusions inferred from missing pairs")
        break
    nxt = []
    for a in live:
        z = pack(w & v for w,v in zip(W[a],newW[a]))
        for bound in obligations[a].values():
            z &= bound
        newW[a] = single[a].kernel(unpack(z),req) if z else None
        if newW[a] is not None:
            nxt.append(a)
    BW = base.kernel([w & (lo | (bm(nxt)<<n)) for w in base.safe],breq)
    print("sweep",iteration,dict(stats),"viable single types",len(nxt),
          "conditional pair types",sum(newS[a].bit_count() for a in nxt),
          "conditional states",sum(w.bit_count() for a in nxt for w in newW[a]),
          "base roots survive",BW is not None,"seconds",round(monotonic()-start,1),flush=True)
    if BW is None:
        print("EXCLUDED original root: its required alternative relay cannot coexist with it.")
        break
    if nxt==live and all(newW[a]==W[a] and newS[a]==sup[a] for a in nxt):
        print("PAIR-CONSISTENT FIXED POINT; not a realized graph.")
        break
    live,W,sup = nxt,newW,newS
```
