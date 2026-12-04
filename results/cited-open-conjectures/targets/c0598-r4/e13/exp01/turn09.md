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
    cols = [((U//((1<<(2<<i))-1))*(((1<<(1<<i))-1)<<(1<<i))) for i in range(n)]
    ans = []
    for t in combinations(range(n-1),3):
        f = t+(n-1,)
        cells = [U]
        for j in f:
            cells = [c & ~cols[j] for c in cells]+[c & cols[j] for c in cells]
        ans.append((f,cells))
    return ans

@lru_cache(maxsize=32)
def bans(G,e):
    n = len(G)
    if n<4:
        return (0,)*(1<<n)
    sh = 1<<(n-1)
    old = [b|(b<<sh) for b in bans(G[:-1],e)]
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

@lru_cache(maxsize=1024)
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
        self.Z = Z = named(G)
        self.g = g = good(G)
        B = bans(G,1)
        self.A = A = Z.copy()+[0]*(1<<n)
        for a in bits(g):
            for j in bits(a):
                A[j] |= 1<<(n+a)
            A[n+a] = a | ((g & ~B[a])<<n) | (1<<(n+a))
        self.rows,self.idx = rowdata(n)
        U = ((1<<n)-1) | (g<<n)
        self.safe = [U & ~(A[a]|A[b]|A[c]) for a,b,c in self.rows]
        self.moves = [tuple({self.idx[tuple(sorted(d))]
                             for d in product(*(bits(Z[c]) for c in C))})
                      for C in self.rows]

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

def assess(F,Y,deadline):
    n = len(F)
    base = Model(F)
    Z = base.Z
    # Add the missing gateway of the original root. Now the original,
    # rotated, twice-rotated and three alternative positions are all named.
    req0 = [((3,4,Y),1),((2,3,Y),6),((2,3,4),0),
            ((1,2,4),7),((1,2,3),5),((0,1,3),8)]
    req = [(base.idx[tuple(sorted(C))],1<<r) for C,r in req0]
    W = base.kernel(base.safe,req)
    if W is None:
        return "excluded/base",[]
    lo = (1<<n)-1
    hi = (1<<(1<<n))-1
    # Each tuple is a legal pincer destination and its pre-move robber.
    oblig = {(base.idx[C],r) for C,r in [((0,2,4),1),((1,3,5),0),((0,2,4),5)]}
    counts = {}
    for i,rb in req:
        r = rb.bit_length()-1
        for d in base.moves[i]:
            opts = W[d] & base.A[r]
            if not opts & lo:
                counts[d,r] = (opts>>n).bit_count()
    oblig.update(sorted(counts,key=lambda k:(counts[k],k))[:4])
    oblig = sorted(oblig)
    witnesses = sorted(set(m for d,r in oblig for m in bits((W[d] & base.A[r])>>n)))
    em = [rowdata(n+1)[1][C] for C in base.rows]
    preq = [(em[i],b) for i,b in req]
    stride = (n+(1<<n)+7)//8
    nr = len(W)
    def pack(ws):
        return int.from_bytes(b''.join(w.to_bytes(stride,'little') for w in ws),'little')
    def unpack(z):
        raw = z.to_bytes(stride*nr,'little')
        return [int.from_bytes(raw[i:i+stride],'little') for i in range(0,len(raw),stride)]

    # lim[m] is a simultaneous bound on ALL base rows if type m occurs.
    # None denotes no assumed type. A zero bound excludes the condition.
    keys = [None]+witnesses
    lim = dict.fromkeys(keys,pack(W))
    models = {}
    prevlim = {}
    projected = {}
    response = {}
    trace = []
    while True:
        for m in keys:
            if monotonic()>deadline:
                return "unfinished",trace
            if prevlim.get(m)==lim[m]:
                continue
            prevlim[m] = lim[m]
            pr = 0
            resp = 0
            if lim[m]:
                bound = unpack(lim[m])
                if m is None:
                    V = base.kernel(bound,req)
                    if V is not None:
                        pr = pack(V)
                else:
                    if m not in models:
                        models[m] = Model(F+(m,))
                    Q = models[m]
                    V = Q.safe.copy()
                    for i,j in enumerate(em):
                        a = bound[i]>>n
                        V[j] &= ((bound[i]&lo) | (((a>>m)&1)<<n) |
                                 ((a | (a<<(1<<n)))<<(n+1)))
                    V = Q.kernel(V,preq)
                    if V is not None:
                        pp = []
                        for j in em:
                            a = V[j]>>(n+1)
                            p = (V[j]&lo) | (((a & hi) | (a>>(1<<n)))<<n)
                            if V[j] & (1<<n):
                                p |= 1<<(n+m)
                            pp.append(p)
                        pr = pack(pp)
                        resp = bm(h for h,(d,r) in enumerate(oblig)
                                  if V[em[d]] & (1<<n) and m & (1<<r))
            projected[m],response[m] = pr,resp
        if not projected[None]:
            return "excluded",trace

        # In a real graph, each obligatory move has ONE actual winning
        # reply. If no old named reply works, that reply can itself be
        # named in its probe. Every winning state of this same graph
        # must project into that probe, across ALL rows simultaneously.
        # Take a union over alternatives, never an intersection over
        # vertices that need not coexist. Repeat also conditional on m.
        trace.append((len(witnesses),sum(bool(projected[m]) for m in witnesses),
                      projected[None].bit_count()))
        new = {}
        cache = {}
        for m in keys:
            z = projected[m] & projected[None]
            if z:
                rows = unpack(z)
                for h,(d,r) in enumerate(oblig):
                    opts = rows[d] & base.A[r]
                    if opts & lo:
                        continue
                    choices = tuple(b for b in bits(opts>>n) if response[b] & (1<<h))
                    if choices not in cache:
                        p = 0
                        for b in choices:
                            p |= projected[b]
                        cache[choices] = p
                    z &= cache[choices]
                    if not z:
                        break
            new[m] = z
        if not new[None]:
            return "excluded/disjunction",trace
        if new==lim:
            return "fixed",trace
        lim = new

C6 = (0,1,2,4,8,17)
cores = [(18,9,228),(18,73,164),(18,73,100),(18,73,228)]
tasks = []
for gates in cores:
    F = C6+gates
    # Y is adjacent to 0 and 4, missing 1,2,3,6,7. Adjacencies
    # to 5 (the second rotation reply) and 8 are unconstrained.
    on,off = bm([0,4]),bm([1,2,3,6,7])
    Z = named(F)
    for Y in range(9):
        if not ((on|off)>>Y)&1 and Z[Y]&on==on and not Z[Y]&off:
            tasks.append((F,Y))
    for a in bits(good(F)):
        if a&on==on and not a&off:
            tasks.append((F+(a,),9))
print("three-rotation cores with the original gateway restored",len(tasks),
      "by gate triple",dict(Counter(F[6:9] for F,Y in tasks)),flush=True)
start = monotonic()
stats = Counter()
for j,(F,Y) in enumerate(sorted(tasks,key=lambda xy:(len(xy[0]),xy[0]))):
    remaining = start+242-monotonic()
    if remaining<1:
        break
    deadline = monotonic()+remaining/(len(tasks)-j)
    status,tr = assess(F,Y,deadline)
    stats[status] += 1
    print("earlier masks",F[6:],"Y",Y,status,
          "(witness probes, viable probes, base states)",tr,
          "seconds",round(monotonic()-start,1),flush=True)
print("totals",dict(stats),"of",len(tasks))
```
