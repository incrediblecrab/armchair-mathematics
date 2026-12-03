```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter, defaultdict
import numpy as np

def bits(xs): return sum(1 << x for x in xs)
def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def union(xs): return reduce(or_, xs, 0)

E = [(0,1),(2,3),(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),
     (5,0),(5,1),(6,2),(6,3)]
A = sorted(E + [(v,u) for u,v in E])
out = [[(j,v) for j,(u,v) in enumerate(A) if u==i] for i in range(7)]
def gen(i,mi,mo,m):
    if i==7:
        z = list(ids(mi & mo & 31))
        if (mi|mo)&31 == 31 and len(z)==2:
            for t,h in (z,z[::-1]): yield t,h,mi,mo,m
        return
    yield from gen(i+1,mi,mo,m)
    for j,v in out[i]:
        if mi>>v&1 or (i>=5 and mi>>i&1) or (v>=5 and mo>>v&1): continue
        yield from gen(i+1,mi|1<<v,mo|1<<i,m|1<<j)

def reach(r,u,live):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        new = r[b.bit_length()-1] & live & ~seen
        todo = (todo^b) | new
        seen |= new
    return seen

def signature(r,T,live):
    m = 0
    for i,u in enumerate(T):
        if live>>u&1:
            a = reach(r,u,live)
            m |= bits(4*i+j for j,v in enumerate(T) if i!=j and a>>v&1)
    return m

def minimal(ms):
    ans = []
    for m in sorted(set(ms),key=lambda x:(x.bit_count(),x)):
        if not any((a&m)==a for a in ans): ans.append(m)
    return tuple(ans)

T = [(2*i,2*i+1,8+(i-1)%4,8+i) for i in range(4)]
COMP = bits(4*i+j for i in range(4) for j in range(4) if i!=j)
@lru_cache(None)
def ext(pos,transfer,dead,g=-1):
    r = [0]*12
    live = 4095 ^ bits(T[0][j] for j in ids(dead))
    if g>=0: live &= ~(1<<(8+g))
    for i in range(4): r[2*i] |= 1<<(2*((i+2)%4)+1)
    for i in range(1,4):
        for z in ids(transfer if i==pos else COMP):
            r[T[i][z//4]] |= 1<<T[i][z%4]
    return signature(r,T[0],live)

raw = []
C = [{},{},{}]
D1 = (0,1,2,4,8)
S2 = [bits(s) for s in combinations(range(7),2)]
for t,h,mi,mo,m in gen(0,0,0,0):
    r = [bits(v for j,v in row if not m>>j&1) for row in out]
    assert all(reach(r,u,31)==31 for u in range(5))
    assert all(r[g]&31 and any(r[u]>>g&1 for u in range(5)) for g in (5,6))
    term = (t,h,5,6)
    q = r+[bits((5,6,h))]
    for u in (5,6,t): q[u] |= 128
    if any(reach(q,u,255^s)!=255^s for s in S2 for u in ids(255^s)): continue
    cl = []
    for pos in (1,2,3):
        profile = []
        for dead in D1:
            dg = (64 if pos==3 and dead&4 else 0)|(32 if pos==1 and dead&8 else 0)
            profile.append(minimal(ext(pos,signature(r,term,127^dg^(1<<u)),dead)
                                   for u in range(5)))
        prof = tuple(profile)
        cl.append(C[pos-1].setdefault(prof,len(C[pos-1])))
    raw.append((t,h,mi,mo,m,tuple(r),tuple(cl)))

@lru_cache(None)
def aug(term,rel):
    a = [0]*7
    for z in ids(rel): a[term[z//4]] |= 1<<term[z%4]
    return a

patterns = []
groups = defaultdict(list)
gclasses = defaultdict(lambda:[0,0,0])
def options(g,mi,mo):
    return [1] if mi>>g&1 else [0] if mo>>g&1 else [0,1]

for t,h,mi,mo,m,r,cl in raw:
    term = (t,h,5,6)
    typed = []
    for ql,qr in product(options(5,mi,mo),options(6,mi,mo)):
        Q = ((mi&31)&~(1<<h)) | ql<<5 | qr<<6
        heavy = bits(j for j,(u,v) in enumerate(A)
                     if not m>>j&1 and Q>>u&1 and not Q>>v&1)
        L = 2*ql + (1-((mi|mo)>>5&1))
        R = 2*qr + ((mi|mo)>>6&1)
        typed.append((L,R,heavy))
    tested = list(ids(union(heavy for L,R,heavy in typed)))

    @lru_cache(None)
    def broken(s,rel):
        # Test actual alternate directed paths, not a cut CNF. Exterior
        # shortcuts persist even when they parallel the deleted arc.
        a = aug(term,rel)
        rr = [x|y for x,y in zip(r,a)]
        fail = 0
        for j in tested:
            u,v = A[j]
            if s & ((1<<u)|(1<<v)): continue
            save = rr[u]
            rr[u] = (r[u] & ~(1<<v)) | a[u]
            if not reach(rr,u,127^s)>>v&1: fail |= 1<<j
            rr[u] = save
        return fail

    assert not broken(0,0)  # two exterior deletions cannot kill the local bypass
    base = 0
    for s in S2:
        dead = bits(j for j,u in enumerate(term) if s>>u&1)
        base |= broken(s,ext(0,0,dead))
    ws = [[0]*len(c) for c in C]
    for u in range(7):
        dead = bits(j for j,v in enumerate(term) if v==u)
        for g in (1,2): base |= broken(1<<u,ext(0,0,dead,g))
        for p,c in enumerate(C):
            for profile,k in c.items():
                ws[p][k] |= union(broken(1<<u,rel) for rel in profile[D1.index(dead)])
    broken.cache_clear()
    powers = [[union(w[k] for k in ids(mask)) for mask in range(1<<len(w))] for w in ws]
    for L,R,heavy in typed:
        pat = (L,R,cl,heavy & ~base,powers)
        groups[L,R].append(pat)
        patterns.append(pat)
        for p,k in enumerate(cl): gclasses[L,R][p] |= 1<<k

print("retained ordered bags / typed bags / exterior class counts:",
      len(raw),len(patterns),[len(c) for c in C],flush=True)

def cost(p,z):
    return (p[3] & ~union(w[k] for w,k in zip(p[4],z))).bit_count()

@lru_cache(None)
def relaxed(L,R,z):
    return min(cost(p,z) for p in groups[L,R])

gatehist = Counter()
for cyc in product(range(4),repeat=4):
    gr = [(cyc[i-1],cyc[i]) for i in range(4)]
    if not all(g in groups for g in gr): continue
    n = 0
    for i,(L,R) in enumerate(gr):
        z = tuple(gclasses[gr[(i+j)%4]][j-1] for j in (1,2,3))
        n += relaxed(L,R,z)
    gatehist[n] += 1
print("lower bounds using only gate compatibility, histogram over gate cycles:",
      sorted(gatehist.items()),flush=True)

# Exact joint profile consistency: min-plus matrices indexed by gate
# signature. A closed walk is precisely a compatible four-bag choice.
classes = sorted({p[2] for p in patterns})
INF = 100
@lru_cache(None)
def matrix(cl,z):
    M = np.full((4,4),INF,dtype=np.int32)
    for p in patterns:
        L,R,own,_,_ = p
        if own==cl: M[L,R] = min(M[L,R],cost(p,z))
    return M

def mp(A,B): return (A[:,:,None]+B[None,:,:]).min(axis=1)
exacthist = Counter()
for cyc in product(classes,repeat=4):
    ms = [matrix(cyc[i],tuple(1<<cyc[(i+j)%4][j-1] for j in (1,2,3)))
          for i in range(4)]
    best = int(reduce(mp,ms).diagonal().min())
    if best<INF: exacthist[best] += 1
print("joint triples:",classes)
print("exact transfer lower bounds over compatible exterior-class cycles:",
      sorted(exacthist.items()),"minimum:",min(exacthist),flush=True)

# Independent check of the fourfold-symmetric attaining digraph.
adj = [0]*24
for i in range(4):
    lab = [6*i+j for j in range(5)]+[6*((i-1)%4)+5,6*i+5]
    for u,v in A:
        if (u,v) not in {(0,2),(2,4),(3,1),(5,0)}: adj[lab[u]] |= 1<<lab[v]
    adj[6*i] |= 1<<(6*((i+2)%4)+2)
F = (1<<24)-1
lives = [F^bits(s) for d in range(3) for s in combinations(range(24),d)]
def failures(rows):
    rev = [bits(u for u,r in enumerate(rows) if r>>v&1) for v in range(24)]
    n = 0
    for live in lives:
        u = (live & -live).bit_length()-1
        n += reach(rows,u,live)!=live or reach(rev,u,live)!=live
    return n
print("symmetric attainer failures before arc deletion:",failures(adj))
critical = Counter()
disp = []
for u,r in enumerate(adj):
    for v in ids(r):
        adj[u] ^= 1<<v
        f = failures(adj)
        adj[u] ^= 1<<v
        critical[f] += 1
        if not f: disp.append((u,v))
print("arc histogram by number of failing deletions among all 301:",sorted(critical.items()))
print("dispensable arcs:",disp)
assert len(disp)==min(exacthist)
```
