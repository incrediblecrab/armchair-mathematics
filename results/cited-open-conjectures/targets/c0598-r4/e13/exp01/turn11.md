```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent finite-horizon check. Do not assume a rotation reply, or
# use any prior exclusion. Name ONLY the reply to (0,1,3) at root 5.
# Its cycle mask is 36 or 52. Test BOTH, with all three cops mobile.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(vs):
    return sum(1<<v for v in set(vs))

P6 = set()
for p in permutations(range(6)):
    P6.add(sum(1<<(max(i,j)*(max(i,j)-1)//2+min(i,j))
               for i,j in zip(p,p[1:])))
assert len(P6)==360

@lru_cache(None)
def cells(n,f):
    U = (1<<(1<<n))-1
    C = [U]
    for j in f:
        L = 1<<j
        z = U//((1<<(2*L))-1)*(((1<<L)-1)<<L)
        C = [w & ~z for w in C]+[w & z for w in C]
    return C

def code(G,f):
    return sum(((G[v]>>u)&1)<<(j*(j-1)//2+i) for j,v in enumerate(f)
               for i,u in enumerate(f[:j]))

@lru_cache(maxsize=256)
def valid(G):
    # Independent single-extension table: inspect every induced five-set.
    n = len(G)
    allowed = (1<<(1<<n))-1
    for f in combinations(range(n),5):
        h = code(G,f)
        for b in forb5[h]:
            allowed &= ~cells(n,f)[b]
    return allowed

forb5 = [[a for a in range(32) if h+(a<<10) in P6] for h in range(1024)]
forb4 = {(h,a):[b for b in range(16)
                 if h+(a<<6)+(b<<10)+(1<<14) in P6]
         for h in range(64) for a in range(16)}

@lru_cache(maxsize=64)
def adjacent_bans(G):
    n = len(G)
    if n<4:
        return (0,)*(1<<n)
    sh = 1<<(n-1)
    old = [b | (b<<sh) for b in adjacent_bans(G[:-1])]
    B = old+old
    for t in combinations(range(n-1),3):
        f = t+(n-1,)
        h = code(G,f)
        C = cells(n,f)
        for a in range(16):
            if (bs:=forb4[h,a]):
                cap = sum(C[b] for b in bs)
                for i in bits(C[a]):
                    B[i] |= cap
    return tuple(B)

@lru_cache(None)
def rows(n):
    r = list(combinations_with_replacement(range(n),3))
    return r,{c:i for i,c in enumerate(r)}

@lru_cache(maxsize=12000)
def moves(n,x,y,z):
    idx = rows(n)[1]
    return tuple({idx[tuple(sorted(d))] for d in product(bits(x),bits(y),bits(z))})

class World:
    def __init__(self,G,g=None):
        n = len(G)
        if g is None:
            g = valid(G)
        Z = [(1<<i)|a for i,a in enumerate(G)]
        for i,a in enumerate(G):
            for j in bits(a):
                Z[j] |= 1<<i
        self.A = A = Z.copy()+[0]*(1<<n)
        bans = adjacent_bans(G)
        for m in bits(g):
            for j in bits(m):
                A[j] |= 1<<(n+m)
            A[n+m] = m | ((g & ~bans[m])<<n) | (1<<(n+m))
        r,idx = rows(n)
        U = ((1<<n)-1) | (g<<n)
        self.safe = [U & ~(A[a]|A[b]|A[c]) for a,b,c in r]
        self.moves = [moves(n,Z[a],Z[b],Z[c]) for a,b,c in r]
        self.req = [(idx[1,2,3],1<<5),(idx[0,1,3],1<<6)]

    def prune(self,W,cap):
        for h in range(cap+1):
            if any(not W[i]&b for i,b in self.req):
                return None,h
            if h==cap:
                return W,h
            rr = {}
            for w in set(W):
                z = 0
                for j in bits(w):
                    z |= self.A[j]
                rr[w] = z
            reach = [rr[w] for w in W]
            new = W.copy()
            for i,z in enumerate(W):
                if z:
                    for d in self.moves[i]:
                        z &= reach[d]
                        if not z:
                            break
                    new[i] = z
            if W==new:
                return W,h
            W = new

# Each probe names one or two arbitrary distinct exterior vertices of
# the actual graph, with NO assumption that their masks are distinct.
n = 7
T = 1<<n
lo = T-1
block = (1<<T)-1
r1,idx1 = rows(n+1)
idx2 = rows(n+2)[1]
embed = [[idx2[tuple(sorted(n+s if v==n else v for v in C))] for C in r1]
         for s in (0,1)]

def liftmask(z,s):
    if s==0:
        return z | (z<<(2*T))
    a,b = z&block,z>>T
    return a | (a<<T) | (b<<(2*T)) | (b<<(3*T))

def lift(w,s,b):
    return (w&lo) | (((w>>n)&1)<<(n+s)) | (((w>>(n+1+b))&1)<<(n+1-s)) | (
        liftmask(w>>(n+1),s)<<(n+2))

def project(w,s,b):
    z = w>>(n+2)
    if s==0:
        z = (z | (z>>(2*T))) & ((1<<(2*T))-1)
    else:
        z = ((z|(z>>T)) & block) | ((((z>>(2*T))|(z>>(3*T))) & block)<<T)
    return (w&lo) | (((w>>(n+s))&1)<<n) | (((w>>(n+1-s))&1)<<(n+1+b)) | (z<<(n+1))

stride = ((n+1)+2*T+7)//8
def pack(ws):
    return int.from_bytes(b''.join(w.to_bytes(stride,'little') for w in ws),'little')
def unpack(z):
    raw = z.to_bytes(stride*len(r1),'little')
    return [int.from_bytes(raw[i:i+stride],'little') for i in range(0,len(raw),stride)]

# Cache single-extension masks of the 9-vertex pair worlds without
# constructing a new five-set table per world: only new five-sets count.
@lru_cache(maxsize=256)
def new_fives(H):
    n = len(H)+1
    return [(f,code(H,f),cells(n,f+(n-1,))) for f in combinations(range(n-1),4)]

@lru_cache(maxsize=15000)
def valid_child(H,m):
    g = valid(H)
    g |= g<<(1<<len(H))
    for f,h,C in new_fives(H):
        a = sum(((m>>v)&1)<<i for i,v in enumerate(f))
        for b in forb5[h+(a<<6)]:
            g &= ~C[b]
    return g

C6 = (0,1,2,4,8,17)
assert [m for m in bits(valid(C6)) if m&32 and not m&11]==[36,52]
start = monotonic()
def run(t,deadline):
    F = C6+(t,)
    M0 = World(F)
    U = valid(F)
    live = list(bits(U))
    one = {a:World(F+(a,)) for a in live}
    W,sup = {},{}
    H = 0
    for a in live:
        W[a],h = one[a].prune(one[a].safe,4)
        H = max(H,h)
        sup[a] = valid(F+(a,))
    live = [a for a in live if W[a] is not None]
    print("reply mask",t,"single worlds",len(live),"initial horizon",H,flush=True)
    for it in range(1,7):
        S = dict.fromkeys(live,0)
        NW = {a:[w & ((1<<(n+1))-1) for w in W[a]] for a in live}
        obligation = {a:{(d,r):0 for C,r in [((1,2,3),5),((0,1,3),6)]
                         for d in one[a].moves[idx1[C]]
                         if not W[a][d] & one[a].A[r] & ((1<<(n+1))-1)}
                      for a in live}
        hp = hs = 0
        count = Counter()
        for j,a in enumerate(live):
            if monotonic()>deadline:
                print("incomplete sweep; no exclusion",flush=True)
                return
            for b in live[j:]:
                for e in (0,1):
                    ab,ba = b+(e<<n),a+(e<<n)
                    if not (sup[a]>>ab)&(sup[b]>>ba)&1:
                        continue
                    G = F+(a,ab)
                    gg = valid_child(G[:-1],ab)
                    if count["worlds"]%521==0:
                        assert gg==valid(G)
                    P = World(G,gg)
                    allow = ((1<<(n+2))-1) | ((liftmask(sup[a],0)&liftmask(sup[b],1))<<(n+2))
                    V = [w&allow for w in P.safe]
                    for s,m,z in [(0,a,ab),(1,b,ba)]:
                        for k,i in enumerate(embed[s]):
                            V[i] &= lift(W[m][k],s,z)
                    V,h = P.prune(V,4)
                    hp = max(hp,h)
                    count["worlds"] += 1
                    if V is None:
                        continue
                    count["viable"] += 1
                    for s,m,z in [(0,a,ab),(1,b,ba)]:
                        S[m] |= 1<<z
                        bit = 1<<(n+1+z)
                        other = 1<<(n+1-s)
                        for k,i in enumerate(embed[s]):
                            if V[i]&other:
                                NW[m][k] |= bit
                        hits = [dr for dr in obligation[m] if (z>>dr[1])&1
                                and V[embed[s][dr[0]]]&other]
                        if hits:
                            v = pack(project(V[i],s,z) for i in embed[s])
                            for dr in hits:
                                obligation[m][dr] |= v
        nxt = []
        for a in live:
            z = pack(w&u for w,u in zip(W[a],NW[a]))
            for bound in obligation[a].values():
                z &= bound
            V,h = one[a].prune(unpack(z),4)
            hs = max(hs,h)
            if V is not None:
                nxt.append(a)
                NW[a] = V
        # Starting bounds cover true W_H if both designated positions
        # survive H. Pair deletions cost hp. A required reply has one
        # round less than its parent, hence +1. Single deletions cost hs.
        H += hp+1+hs
        B,hb = M0.prune([w & (lo | (mask(nxt)<<n)) for w in M0.safe],8)
        print("mask",t,"sweep",it,dict(count),"types left",len(nxt),
              "horizons (pair,reply,single; total)",(hp,1,hs,H),
              "base deletions",hb,"both roots possible",B is not None,
              "seconds",round(monotonic()-start,1),flush=True)
        if B is None:
            # At this stage the type exclusions require the graph's
            # two roots to survive H. Base pruning starts at W0 with
            # that support, so only max(H,hb) is needed, not H+hb.
            print("joint W_h exclusion at h =",max(H,hb),"for t mask",t,flush=True)
            return
        if live==nxt and all(S[a]==sup[a] and NW[a]==W[a] for a in nxt):
            print("fixed relaxation, not exclusion",flush=True)
            return
        live,sup,W = nxt,S,NW
for t,budget in [(52,106),(36,137)]:
    run(t,monotonic()+budget)
```
