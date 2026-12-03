```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="trace15-", dir="."))
print("WORK", work.resolve(), flush=True)
src = r'''
from math import comb
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import gzip, json, time
import numpy as np

D = 15
MASK = (1 << D) - 1
J = range(D + 1)

def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def benchmarks(p, q):
    return [2 * L(p + 2*r, r) * L(q + 2*(7-r), 7-r) for r in range(8)]

# All triples below use the order (a, S, b); bit 0 is middle point 1.
def passes(u, v):
    a, s, b = u
    c, t, e = v
    h = max(a+c, s.bit_count()+t.bit_count()+b+e-D)
    return any((s & ((1<<j)-1)).bit_count() +
               (t & ((1<<j)-1)).bit_count() - j >= h for j in J)

def product(u, r):
    a, s, b = u
    return ((s & ((1<<(2*r))-1)).bit_count() >= a+r and
            (s >> (2*r+1)).bit_count()+b <= 7-r)

def types(p, q):
    out = []
    for s in range(1<<D):
        k = s.bit_count()
        H = max(2*(s & ((1<<j)-1)).bit_count()-j for j in J)
        for a in range(min(p, H//2)+1):
            for b in range(min(q, (H+D-2*k)//2)+1):
                out.append((a,s,b))
    return out

def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

class Graph:
    def __init__(self, V):
        self.V = V
        n = len(V)
        a,s,b = np.array(V, dtype=np.int32).T
        k = np.array([int(t).bit_count() for t in s], dtype=np.int8)
        f, g = [], []
        for j in J:
            cnt = np.array([(int(t)&((1<<j)-1)).bit_count() for t in s], dtype=np.int8)
            x, y = cnt-a, D-j-k+cnt-b
            f.append({h:pack(x >= h) for h in range(-7, 24)})
            g.append({h:pack(y >= h) for h in range(-7, 24)})
        self.top = pack(a+b == 7)
        self.spec = []
        for a0,t,b0 in V:
            # At any other j, the prefix surplus cannot beat both
            # neighboring peaks, irrespective of the second trace.
            peaks = [0,D]+[j for j in range(1,D) if (t>>(j-1))&3 == 1]
            k0 = t.bit_count()
            u, v = [], []
            for j in peaks:
                c = (t & ((1<<j)-1)).bit_count()
                u.append(f[j][j-c+a0])
                v.append(g[j][k0-c+b0])
            self.spec.append((u,v))
        self.full = (1<<n)-1

    def row(self, i):
        x = y = 0
        us, vs = self.spec[i]
        for z in us: x |= z
        for z in vs: y |= z
        z = x & y
        a,_,b = self.V[i]
        if a+b == 7:
            z = (z & ~self.top) | (1<<i)
        return z

def quotient(V, p, q):
    G = Graph(V)
    buckets = defaultdict(list)
    reps, group, W = [], [], []
    nb = (len(V)+7)//8
    for i, u in enumerate(V):
        row = G.row(i)
        assert (row>>i)&1
        key = hash(row.to_bytes(nb, "little"))
        for g in buckets[key]:
            if row == G.row(reps[g]):
                break
        else:
            g = len(reps)
            reps.append(i)
            W.append(0)
            buckets[key].append(g)
        group.append(g)
        W[g] += comb(p,u[0])*comb(q,u[2])
    return [V[i] for i in reps], group, W

def lowbit(x):
    return (x & -x).bit_length()-1

def bits(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x ^= y

def solve(p, q, folder):
    start = time.monotonic()
    V = types(p,q)
    R, group, W = quotient(V,p,q)
    Bv = benchmarks(p,q)
    B = max(Bv)
    print("INSTANCE", (p+q+D,p,q), "all splits", Bv, "threshold", B+1,
          "types", len(V), "true-twin classes", len(R),
          "top types", [u for u in V if u[0]+u[2]==7], flush=True)

    # The best products with at most one top are explicit clique seeds.
    seeds = []
    for r in range(8):
        for e in (0,1):
            Q = set()
            for u, g in zip(V,group):
                if product(u,r) and (u[0]+u[2]<7 or u[1]==(1<<(2*r+e))-1):
                    Q.add(g)
            seeds.append((sum(W[g] for g in Q),r,e,Q))
    seeds.sort(key=lambda t:(-t[0],t[1],t[2]))
    incumbent,r,e,Q = seeds[0]
    G = Graph(R)
    anchor = pack(np.array([i in Q for i in range(len(R))]))
    for i in Q:
        assert (G.row(i)&anchor) == anchor
    print("SEED", incumbent, "r,e", (r,e), "target deficit", B+1-incumbent,
          "elapsed", round(time.monotonic()-start,1), flush=True)

    def hit(ids):
        selected = set(ids)
        us = [v for v,g in zip(V,group) if g in selected]
        assert sum(u[0]+u[2]==7 for u in us)<=1
        assert all(passes(x,y) for i,x in enumerate(us) for y in us[:i+1])
        value = sum(comb(p,a)*comb(q,b) for a,s,b in us)
        assert value > max(Bv)
        name = folder / f"hit-{p}-{q}.json"
        name.write_text(json.dumps(dict(p=p,q=q,d=D,types=us,value=value,splits=Bv)))
        print("HIT", value, "splits", Bv, "types", us, flush=True)

    if incumbent>B:
        hit(Q)
        return

    # Try all one-vertex trades, retaining every compatible planted vertex.
    # This also identifies the hardest outside vertices for the upper certificate.
    costs = []
    for i in range(len(R)):
        nr = G.row(i)
        holes = (anchor if i not in Q else G.full^anchor) & ~nr
        costs.append(holes.bit_count())
        if i not in Q and costs[-1] <= W[i]+incumbent-B-1:
            lost = sum(W[j] for j in bits(holes))
            if incumbent-lost+W[i]>B:
                hit((Q-set(bits(holes)))|{i})
                return
    memberships = [0]*len(R)
    for _,rr,ee,P in seeds:
        for i in P: memberships[i] += 1
    order = sorted(range(len(R)),key=lambda i:
                   (i in Q, costs[i], -memberships[i], -W[i], R[i]))
    del G
    U = [R[i] for i in order]
    G = Graph(U)
    remain = [W[i] for i in order]
    active = G.full
    anchor = pack(np.array([i in Q for i in order]))
    adj = lru_cache(maxsize=256)(G.row)
    ub = classes = pair_checks = 0
    name = folder / f"cover-{p}-{q}.jsonl.gz"
    with gzip.open(name,"wt",compresslevel=2) as out:
        print(json.dumps({"p":p,"q":q,"d":D,"at_most_one_top":True,
                          "representatives":U,"initial_weights":remain[:]}),file=out)
        while active:
            i = lowbit(active)
            C = [i]
            available = active & ~adj(i)
            eligible = available & anchor
            if eligible:
                j = lowbit(eligible)
                C.append(j)
                available &= ~adj(j)
            while available:
                j = lowbit(available)
                C.append(j)
                available &= ~adj(j)
            m = min(remain[i] for i in C)
            for k,i in enumerate(C):
                for j in C[:k]:
                    assert (U[i][0]+U[i][2]==U[j][0]+U[j][2]==7 or
                            not passes(U[i],U[j]))
                    pair_checks += 1
                remain[i] -= m
                if not remain[i: i+1][0]:
                    active ^= 1<<i
            ub += m
            classes += 1
            print(json.dumps([m,C],separators=(",",":")),file=out)
    assert not any(remain)
    print("COVER",p,q,"exact interval",(incumbent,ub),"UB minus B",ub-B,
          "bins",classes,"checked incompatible pairs",pair_checks,
          "certificate",name,"seconds",round(time.monotonic()-start,1),flush=True)
'''
(work / "trace.py").write_text(src)
ns = {"__name__":"trace15"}
exec(src,ns)
for p,q in [(2,2),(3,4)]:
    ns["solve"](p,q,work)
```
