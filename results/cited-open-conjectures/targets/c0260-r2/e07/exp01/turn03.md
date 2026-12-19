```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import hashlib, random, time
from pysat.solvers import Solver

start = time.monotonic()
cycles = [(0,5,7,4,11,14,9,10),(1,2,37,38,43,40,42,3,6),
          (8,13,15,12,17,22,24,21,16),(18,19,20,25,23),
          (26,31,29,32,27,28,33,30,35,36,41,39,34)]
def edge(a,b):
    return min(a,b),max(a,b)
F = sorted(edge(v,c[i-1]) for c in cycles for i,v in enumerate(c))
M = [(0,1),(2,7),(3,5),(4,6),(8,9),(10,15),(11,13),(12,14),
     (16,20),(17,18),(19,28),(21,23),(22,25),(24,29),(26,27),
     (30,32),(31,33),(34,38),(35,40),(36,37),(39,42),(41,43)]
B8 = M[:7]+[(19,28)]
r1 = [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(13,19),(15,28)]
m1 = sorted(set(M)-set(B8))+r1
inc = [[] for _ in range(44)]
for i,(u,v) in enumerate(F):
    inc[u].append(i)
    inc[v].append(i)
def decode(m,w):
    return dict(zip(sorted(F+m),map(int,w),strict=True))
def word(col):
    return ''.join(str(col[e]) for e in sorted(col))
def profile(m,col):
    es = F+m
    assert set(col)==set(es) and len(set(es))==66
    assert sorted(v for e in m for v in e)==list(range(44))
    assert all(0<=c<6 for c in col.values())
    for c in range(6):
        group = [e for e in es if col[e]==c]
        ends = {v for e in group for v in e}
        assert len(ends)==2*len(group)
        if c>=2:
            assert sum(u in ends and v in ends for u,v in es)==len(group)
    p = tuple(next(col[e] for e in m if v in e) for v in range(44))
    A = tuple(sum(1<<col[F[i]] for i in inc[v] if col[F[i]]>=2) for v in range(44))
    assert all(p[u]==p[v] and not A[u]&A[v] for u,v in m)
    return p,A

W = [(M,decode(M,"423013110321002150413102101040310242131003150412103101002410321010")),
     (m1,decode(m1,"354210143023100431201031012104031042131003150412103101002410321010"))]
def x(s,c):
    return 1+6*s+c
def make_solver(fixed,V,P):
    clauses = []
    for s in range(88):
        xs = [x(s,c) for c in range(6)]
        clauses.append(xs)
        clauses.extend([-a,-b] for a,b in combinations(xs,2))
    for v in range(44):
        for a,b in combinations(inc[v]+[44+v],2):
            clauses.extend([-x(a,c),-x(b,c)] for c in range(6))
    for i,(u,v) in enumerate(F):
        for a in [s for s in inc[u] if s!=i]+[44+u]:
            for b in [s for s in inc[v] if s!=i]+[44+v]:
                clauses.extend([-x(a,c),-x(b,c)] for c in range(2,6))
    def join(u,v,g):
        for c in range(6):
            a,b = x(44+u,c),x(44+v,c)
            clauses.extend([g+[-a,b],g+[a,-b]])
        for a in inc[u]:
            for b in inc[v]:
                clauses.extend(g+[-x(a,c),-x(b,c)] for c in range(2,6))
    for u,v in fixed:
        join(u,v,[])
    sel = [529+i for i in range(len(P))]
    for k,(u,v) in enumerate(P):
        join(u,v,[-sel[k]])
    single = {v:sel[-1]+1+i for i,v in enumerate(V)}
    for v in V:
        a,b = inc[v]
        clauses.append([-single[v],x(a,1),x(b,1)])
    return Solver(name="g4",bootstrap_with=clauses),sel,single

def kth_bit(bits,k):
    off = 0
    while bits.bit_length()>64:
        cut = bits.bit_length()//2
        upper = bits>>cut
        low_n = bits.bit_count()-upper.bit_count()
        if k<low_n:
            bits ^= upper<<cut
        else:
            off += cut
            bits = upper
            k -= low_n
    for _ in range(k):
        bits &= bits-1
    return off+(bits&-bits).bit_length()-1

def stage(B):
    fixed = sorted(set(M)-set(B))
    V = sorted(v for e in B for v in e)
    P = sorted(set(combinations(V,2))-set(F))
    idx = {e:i for i,e in enumerate(P)}
    base = F+fixed
    seen = {0}
    while True:
        t = seen | {b for a,b in base if a in seen} | {a for a,b in base if b in seen}
        if t==seen:
            break
        seen=t
    assert len(seen)==44
    allmask = (1<<len(V))-1
    @lru_cache(None)
    def steps(mask):
        if not mask:
            return ()
        i = (mask&-mask).bit_length()-1
        tail = mask^(1<<i)
        moves = []
        off = 0
        for j in range(i+1,len(V)):
            if (tail>>j)&1 and (V[i],V[j]) in idx:
                rem = tail^(1<<j)
                w = size(rem)
                if w:
                    moves.append((idx[V[i],V[j]],rem,off,w))
                    off+=w
        return tuple(moves)
    @lru_cache(None)
    def size(mask):
        return sum(a[3] for a in steps(mask)) if mask else 1
    N = size(allmask)
    left = (1<<N)-1
    def unrank(rank):
        m,ls = allmask,[]
        while m:
            k,m,off,_ = next(s for s in steps(m) if s[2]<=rank<s[2]+s[3])
            ls.append(k)
            rank -= off
        return ls
    history = hashlib.sha256()
    modes = Counter()
    best = None
    def apply(m,col,typ):
        nonlocal left,best
        p,A = profile(m,col)
        assert all(p[u]==p[v] and not A[u]&A[v] for u,v in fixed)
        ok = [p[u]==p[v] and not A[u]&A[v] for u,v in P]
        @lru_cache(None)
        def pack(mask):
            if not mask:
                return 1
            r = 0
            for k,sm,o,_ in steps(mask):
                if ok[k]:
                    r |= pack(sm)<<o
            return r
        hit = left & pack(allmask)
        pack.cache_clear()
        gain = hit.bit_count()
        left ^= hit
        modes[typ]+=1
        if gain:
            r = tuple(sorted(set(m)-set(fixed)))
            w = word(col)
            history.update(repr((r,w,gain)).encode()+b'\n')
            if best is None or gain>best[0]:
                best = (gain,typ,r,w,sum(ok))
        return gain
    for m,col in W:
        apply(m,col,"inherited")
    print("block / newly freed / total / inherited cover / inherited witnesses:",
          len(B),sorted(set(B)-set(B8)),N,N-left.bit_count(),len(W),flush=True)
    s,sel,single = make_solver(fixed,V,P)
    def extract(m):
        pos = set(z for z in s.get_model() if z>0)
        c = [next(j for j in range(6) if x(i,j) in pos) for i in range(88)]
        assert all(c[44+u]==c[44+v] for u,v in m)
        return dict(list(zip(F,c[:44]))+[(e,c[44+e[0]]) for e in m])
    rng = random.Random(584 if len(B)==8 else 584+len(B))
    rounds = 0
    while left and time.monotonic()-start<245:
        rank = kth_bit(left,rng.randrange(left.bit_count()))
        pick = unrank(rank)
        m = fixed+[P[k] for k in pick]
        ass = [sel[k] for k in pick]
        if not s.solve(assumptions=ass):
            print("UNVERIFIED unrestricted UNSAT: F =",F,"M' =",sorted(m),flush=True)
            break
        col = extract(m)
        assert apply(m,col,"unrestricted")>=1
        W.append((m,col))
        zero = [x(44+v,0) for v in V]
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
            W.append((m,wide))
        rounds+=1
        if rounds in (10,50,100,200,400):
            print("round / covered / left:",rounds,N-left.bit_count(),left.bit_count(),flush=True)
    s.delete()
    print("FINAL block / rounds / covered / left:",len(B),rounds,N-left.bit_count(),left.bit_count())
    print("witnesses:",sorted(modes.items()),"digest:",history.hexdigest())
    print("best newly covered / type / free matching / lex word / compatible pairs:",best,flush=True)
    done = not left
    steps.cache_clear()
    size.cache_clear()
    return done

if stage(B8):
    stage(B8+[M[7]])
```
