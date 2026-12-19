```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
import random, time
from pysat.solvers import Solver

start = time.monotonic()
cycles = [(0,5,7,4,11,14,9,10),(1,2,37,38,43,40,42,3,6),
          (8,13,15,12,17,22,24,21,16),(18,19,20,25,23),
          (26,31,29,32,27,28,33,30,35,36,41,39,34)]
F = sorted(tuple(sorted((v,c[i-1]))) for c in cycles for i,v in enumerate(c))
M = [(0,1),(2,7),(3,5),(4,6),(8,9),(10,15),(11,13),(12,14),
     (16,20),(17,18),(19,28),(21,23),(22,25),(24,29),(26,27),
     (30,32),(31,33),(34,38),(35,40),(36,37),(39,42),(41,43)]
B8 = M[:7]+[(19,28)]
B = B8+[(12,14)]
fixed = sorted(set(M)-set(B))
V = sorted(v for e in B for v in e)
P = sorted(set(combinations(V,2))-set(F))
idx = {e:i for i,e in enumerate(P)}
inc = [[] for _ in range(44)]
adj = [set() for _ in range(44)]
for i,(u,v) in enumerate(F):
    inc[u].append(i)
    inc[v].append(i)
for u,v in F+fixed:
    adj[u].add(v)
    adj[v].add(u)
comps = []
todo = set(range(44))
while todo:
    root = min(todo)
    seen, stack = {root}, [root]
    while stack:
        u = stack.pop()
        new = adj[u]-seen
        seen.update(new)
        stack.extend(new)
    comps.append(seen)
    todo -= seen
print("freed:",B,"base components:",list(map(sorted,comps)),flush=True)

# Rank all legal matchings lexicographically. For a relation R on pairs,
# bit i of pack(R) says that every edge of matching i belongs to R.
@lru_cache(None)
def steps(mask):
    if not mask:
        return ()
    b = mask & -mask
    i,tail = b.bit_length()-1,mask^b
    opts = tail
    out,off = [],0
    while opts:
        t = opts & -opts
        opts ^= t
        j = t.bit_length()-1
        k = idx.get((V[i],V[j]))
        if k is not None:
            rem = tail^t
            s = size(rem)
            if s:
                out.append((k,rem,off,s))
                off += s
    return tuple(out)
@lru_cache(None)
def size(mask):
    return sum(s[3] for s in steps(mask)) if mask else 1
full = (1<<len(V))-1
N = size(full)
def pack(ok):
    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 1
        out = 0
        for k,rem,off,_ in steps(mask):
            if ok[k]:
                out |= visit(rem)<<off
        return out
    result = visit(full)
    visit.cache_clear()
    return result
def unrank(rank):
    m,out = full,[]
    while m:
        k,m,off,_ = next(s for s in steps(m) if s[2]<=rank<s[2]+s[3])
        out.append(k)
        rank -= off
    return out
def kth(bits,k):
    off = 0
    while bits.bit_length()>64:
        cut = bits.bit_length()//2
        upper = bits>>cut
        low = bits ^ (upper<<cut)
        n = low.bit_count()
        if k<n:
            bits = low
        else:
            off += cut
            bits = upper
            k -= n
    for _ in range(k):
        bits &= bits-1
    return off+(bits&-bits).bit_length()-1

# Remove EXACTLY disconnected completions: their matching crosses no
# edge of at least one nontrivial cut of the base components.
disconnected = 0
for subset in range(1,(1<<len(comps))-1,2):
    side = set().union(*(c for i,c in enumerate(comps) if subset>>i&1))
    disconnected |= pack([(u in side)==(v in side) for u,v in P])
left = ((1<<N)-1)^disconnected
C = left.bit_count()
del disconnected
print("legal / disconnected / connected:",N,N-C,C,flush=True)

def x(s,c):
    return 1+6*s+c
cnf = []
for slot in range(88):
    xs = [x(slot,c) for c in range(6)]
    cnf.append(xs)
    cnf.extend([-a,-b] for a,b in combinations(xs,2))
for v in range(44):
    for a,b in combinations(inc[v]+[44+v],2):
        cnf.extend([-x(a,c),-x(b,c)] for c in range(6))
for i,(u,v) in enumerate(F):
    for a in [s for s in inc[u] if s!=i]+[44+u]:
        for b in [s for s in inc[v] if s!=i]+[44+v]:
            cnf.extend([-x(a,c),-x(b,c)] for c in range(2,6))
def join(u,v,g):
    for c in range(6):
        a,b = x(44+u,c),x(44+v,c)
        cnf.extend([g+[-a,b],g+[a,-b]])
    for a in inc[u]:
        for b in inc[v]:
            cnf.extend(g+[-x(a,c),-x(b,c)] for c in range(2,6))
for u,v in fixed:
    join(u,v,[])
sel = [529+i for i in range(len(P))]
for k,(u,v) in enumerate(P):
    join(u,v,[-sel[k]])
single = {v:sel[-1]+1+i for i,v in enumerate(V)}
for v in V:
    a,b = inc[v]
    cnf.append([-single[v],x(a,1),x(b,1)])
s = Solver(name="g4",bootstrap_with=cnf)

def extract(m):
    pos = set(z for z in s.get_model() if z>0)
    colors = [next(c for c in range(6) if x(i,c) in pos) for i in range(88)]
    assert all(colors[44+u]==colors[44+v] for u,v in m)
    return dict(list(zip(F,colors[:44]))+[(e,colors[44+e[0]]) for e in m])

history = sha256()
modes = Counter()
best = None
def apply(m,col,typ):
    global left,best
    es = F+m
    assert len(set(es))==66 and sorted(v for e in m for v in e)==list(range(44))
    assert set(col)==set(es) and all(0<=c<6 for c in col.values())
    for c in range(6):
        group = [e for e in es if col[e]==c]
        ends = {v for e in group for v in e}
        assert len(ends)==2*len(group)
        if c>=2:
            assert sum(u in ends and v in ends for u,v in es)==len(group)
    p = {v:col[e] for e in m for v in e}
    A = [sum(1<<col[F[i]] for i in inc[v] if col[F[i]]>=2) for v in range(44)]
    assert all(p[u]==p[v] and not A[u]&A[v] for u,v in m)
    ok = [p[u]==p[v] and not A[u]&A[v] for u,v in P]
    hit = left & pack(ok)
    gain = hit.bit_count()
    left ^= hit
    modes[typ]+=1
    if gain:
        r = tuple(sorted(set(m)-set(fixed)))
        w = ''.join(str(col[e]) for e in sorted(col))
        history.update(repr((r,w,gain)).encode()+b'\n')
        if best is None or gain>best[0]:
            best = (gain,typ,r,w,sum(ok))
    return gain
oldfixed = sorted(set(M)-set(B8))
for m,w in [
    (M,"423013110321002150413102101040310242131003150412103101002410321010"),
    (oldfixed+[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(13,19),(15,28)],
     "354210143023100431201031012104031042131003150412103101002410321010"),
    (oldfixed+[(0,11),(1,8),(2,9),(3,15),(4,5),(6,10),(7,13),(19,28)],
     "140120041050152001413101230105341020310100311542101300410021310210")]:
    apply(m,dict(zip(sorted(F+m),map(int,w),strict=True)),"inherited")

rng = random.Random(593)
zero = [x(44+v,0) for v in V]
rounds = 0
while left and time.monotonic()-start<246:
    rank = kth(left,rng.randrange(left.bit_count()))
    pick = unrank(rank)
    m = fixed+[P[k] for k in pick]
    ass = [sel[k] for k in pick]
    if not s.solve(assumptions=ass):
        print("PENDING independent UNSAT proof; F =",F,"M' =",sorted(m),flush=True)
        break
    assert apply(m,extract(m),"unrestricted")>=1
    if left and s.solve(assumptions=ass+zero):
        wide = extract(m)
        prefs = list(single.values())
        rng.shuffle(prefs)
        while prefs and not s.solve(assumptions=ass+zero+prefs):
            core = set(s.get_core())
            prefs.remove(next(t for t in prefs if t in core))
        if prefs:
            wide = extract(m)
        apply(m,wide,"zero:"+str(len(prefs)))
    rounds += 1
    if rounds in (1,10,50,100,200,400,800):
        print("round / covered connected / remaining:",rounds,C-left.bit_count(),left.bit_count(),flush=True)
s.delete()
print("FINAL: rounds / connected covered / connected remaining:",rounds,C-left.bit_count(),left.bit_count())
print("witness types:",sorted(modes.items()),"transcript SHA256:",history.hexdigest())
print("largest newly covered batch (count,type,free matching,lex word,compatible pairs):",best)
if left:
    print("first remaining free matching:",[P[k] for k in unrank((left&-left).bit_length()-1)])
```
