```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Finish the internal maximum degrees 3 and 4 for fold-free order-13
# residuals. Use the guard-at-a-vertex argument recursively: there must
# be ONE component K0 which survives every individual attachment.
start = monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A)) + (m,)

def components(A,m):
    while m:
        f = c = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & m & ~c
            c |= f
        yield c
        m ^= c

def p6(A):
    def go(p,free):
        x = p[-1]
        opts = free & A[x]
        if len(p)==5:
            return p+(next(bits(opts)),) if opts else None
        for y in bits(opts):
            q = go(p+(y,),free & ~A[x])
            if q:
                return q
    for i in range(len(A)):
        q = go((i,),((1<<len(A))-1) ^ (1<<i))
        if q:
            return q

def evades(A,H,k):
    n = len(A)
    B = tuple(a | 1<<i for i,a in enumerate(A))
    if k==1:
        S = [H & ~b for b in B]
        moves = [tuple(bits(b)) for b in B]
    else:
        C = list(combinations_with_replacement(range(n),2))
        ix = {c:i for i,c in enumerate(C)}
        S = [H & ~(B[i]|B[j]) for i,j in C]
        if not all(S):
            return False
        moves = [{ix[min(a,b),max(a,b)] for a in bits(B[i]) for b in bits(B[j])} for i,j in C]
    while all(S):
        reach = []
        for m in S:
            u = 0
            for i in bits(m):
                u |= B[i]
            reach.append(u)
        T = []
        for m,ds in zip(S,moves):
            for d in ds:
                m &= reach[d]
                if not m:
                    break
            T.append(m)
        if T==S:
            return True
        S = T
    return False

def fresh(A,seen):
    B = tuple(a.bit_count() for a in A)
    key = tuple(sorted((B[i],tuple(sorted(B[j] for j in bits(a))),
                        sum((A[j]&a).bit_count() for j in bits(a)))
                       for i,a in enumerate(A)))
    g = nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    if any(nx.is_isomorphic(g,h) for h in seen[key]):
        return False
    seen[key].append(g)
    return True

def extend_catalog(bases,d,isolates):
    seen = defaultdict(list)
    for A in bases:
        if max(map(int.bit_count,A))>d:
            continue
        eligible = [i for i,a in enumerate(A) if a.bit_count()<d]
        for k in range(0 if isolates else 1,d+1):
            for ss in combinations(eligible,k):
                T = ext(A,sum(1<<j for j in ss))
                if (isolates or all(T)) and not p6(T) and fresh(T,seen):
                    yield T

atlas7 = []
for g in nx.graph_atlas_g():
    if len(g)==7:
        A = tuple(sum(1<<j for j in g[i]) for i in range(7))
        if not p6(A):
            atlas7.append(A)
cat8 = list(extend_catalog(atlas7,4,True))
cat9 = list(extend_catalog(cat8,3,False))
cases = []
for d,cat in [(3,cat9),(4,cat8)]:
    for K in cat:
        if not all(K):
            continue
        full = (1<<len(K))-1
        cc = list(components(K,full))
        hard = [c for c in cc if evades(K,c,1)]
        if hard:
            cases.append((d,K,cc,hard))
print("Unlabeled catalogs: order 8 degree<=4 including isolates:",len(cat8),
      "order 9 degree<=3 without isolates:",len(cat9),
      "root-residue cases:",dict(Counter(d for d,*_ in cases)),flush=True)

pat = {4:defaultdict(set),5:defaultdict(set)}
for k in (4,5):
    pairs = list(combinations(range(k),2))
    for p in permutations(range(4 if k==4 else 6)):
        edges = {tuple(sorted(e)) for e in zip(p,p[1:])}
        code = sum(1<<j for j,e in enumerate(pairs) if e in edges)
        t = 1<<p[0] if k==4 else sum(1<<i for i in range(5) if (i,5) in edges)
        pat[k][code].add(t)

@lru_cache(None)
def tables(n):
    F = (1<<(1<<n))-1
    return F,[F//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

@lru_cache(None)
def subsets(n,k):
    return [(ss,tuple((i,1<<j) for i,j in combinations(ss,2))) for ss in combinations(range(n),k)]

@lru_cache(16000)
def bad(n,ss,c):
    F,pos = tables(n)
    out = 0
    for t in pat[len(ss)][c]:
        u = F
        for j,i in enumerate(ss):
            u &= pos[i] if t>>j & 1 else F^pos[i]
        out |= u
    return out

def masks(A,d):
    n = len(A)
    ok = tables(n)[0] & ~1
    for i,a in enumerate(A):
        if a.bit_count()==d:
            ok &= ~tables(n)[1][i]
    for k in (4,5):
        for ss,pairs in subsets(n,k):
            c = sum(1<<j for j,(i,b) in enumerate(pairs) if A[i]&b)
            if c in pat[k]:
                ok &= ~bad(n,ss,c)
    return [m for m in bits(ok) if m.bit_count()<d]

def fits(A,ms,d):
    cap = tuple(d-a.bit_count() for a in A)
    rows = sorted((tuple(bits(m)) for m in ms),key=len)
    @lru_cache(10000)
    def fill(t,k,c):
        if not k:
            return True
        for j in range(t,len(rows)):
            r = rows[j]
            if len(r)*k>sum(c):
                break
            if all(c[i] for i in r):
                q = list(c)
                for i in r:
                    q[i] -= 1
                if fill(j,k-1,tuple(q)):
                    return True
        return False
    return fill(0,d,cap)

def viable(d,K,cc,ms):
    u = 0
    for m in ms:
        u |= m
    if any(not (u & c) for c in cc):
        return False
    for i in range(len(K)):
        for j in range(len(K)):
            if i!=j and not (K[i] & ~(K[j] | 1<<j)):
                if not any((m>>i & 1) and not (m>>j & 1) for m in ms):
                    return False
    return fits(K,ms,d)

def build(d,K,cc,ms):
    n,h = 13,len(K)
    X = list(range(h,n-1))
    root = n-1
    pool = IDPool()
    tr = pool.id()
    s = Solver(name="g4",bootstrap_with=[[tr]])
    def add(*ls):
        if tr not in ls:
            s.add_clause([l for l in ls if l!=-tr])
    e = [[-tr]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a = ((tr if K[i]>>j & 1 else -tr) if j<h else
             (tr if i in X else -tr) if j==root else pool.id())
        e[i][j] = e[j][i] = a
    for row in e:
        ls = [a for a in row if abs(a)!=tr]
        lo,hi = 2-row.count(tr),d-row.count(tr)
        if hi<0 or lo>len(ls):
            add()
        else:
            if lo>0:
                s.append_formula(CardEnc.atleast(ls,lo,vpool=pool,encoding=EncType.seqcounter).clauses)
            if hi<len(ls):
                s.append_formula(CardEnc.atmost(ls,hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    for c in cc:
        add(*(e[x][j] for x in X for j in bits(c)))
    last = None
    for x in X:
        w = [pool.id() for _ in ms]
        add(*w)
        for t,m in zip(w,ms):
            for j in range(h):
                add(-t,e[x][j] if m>>j & 1 else -e[x][j])
        pref = []
        for t in w:
            p = pool.id()
            add(-t,p)
            if pref:
                add(-pref[-1],p)
                add(-p,t,pref[-1])
            else:
                add(-p,t)
            pref.append(p)
        if last is not None:
            for a,b in zip(last,pref):
                add(-b,a)
        last = pref
    def both(a,b):
        if -tr in (a,b) or a==-b:
            return -tr
        if a==tr or a==b:
            return b
        if b==tr:
            return a
        t = pool.id()
        add(-t,a)
        add(-t,b)
        return t
    for i in range(n):
        for j in range(n):
            if i!=j:
                add(*(both(e[i][k],-e[j][k]) for k in range(n) if k not in (i,j)))
    # Most cases are already impossible from folds, degree and connectivity.
    if not s.solve():
        s.delete()
        return
    safe,reach = {},{}
    for i,j in combinations_with_replacement(range(n),2):
        row = []
        for r in range(n):
            if r in (i,j) or tr in (e[i][r],e[j][r]):
                row.append(-tr)
            else:
                b = pool.id()
                add(-b,-e[i][r])
                add(-b,-e[j][r])
                row.append(b)
        safe[i,j] = safe[j,i] = row
        add(*row)
        out = []
        for r in range(n):
            w = pool.id()
            add(-w,row[r],*(both(e[r][q],row[q]) for q in range(n) if q!=r))
            out.append(w)
        reach[i,j] = reach[j,i] = out
    for a in range(n):
        for j in range(n):
            for r in range(n):
                src = [(safe[i,j][r],tr if i==a else e[i][a])
                       for i in range(n) if safe[i,j][r]!=-tr and (i==a or e[i][a]!=-tr)]
                if src:
                    mid = pool.id()
                    for w,step in src:
                        add(-w,-step,mid)
                    for b in range(n):
                        if j==b or e[j][b]!=-tr:
                            add(-mid,-tr if j==b else -e[j][b],reach[a,b][r])
    return s,tr,e

seen = defaultdict(list)
stats = defaultdict(Counter)
outer = defaultdict(Counter)
pending = []
for case,(d,K,cc,hard) in enumerate(cases):
    if monotonic()-start>267:
        pending.append((case,"unstarted"))
        continue
    C = stats[d]
    pool = masks(K,d)
    groups = set()
    for c in hard:
        ms = tuple(m for m in pool if evades(ext(K,m),c,1))
        if ms not in groups and viable(d,K,cc,ms):
            groups.add(ms)
    if not groups:
        C["component/degree/fold pruning"] += 1
        continue
    for ms in sorted(groups):
        params = build(d,K,cc,ms)
        if params is None:
            C["structural UNSAT groups"] += 1
            continue
        s,tr,e = params
        t0 = monotonic()
        with s:
            while True:
                s.conf_budget(1800)
                ans = s.solve_limited()
                if ans is False:
                    C["game/P6-exhausted groups"] += 1
                    break
                if ans is True:
                    model = set(s.get_model())
                    G = tuple(sum(1<<j for j,l in enumerate(row) if l in model) for row in e)
                    p = p6(G)
                    if p:
                        ls = [(-e[p[i]][p[j]] if j==i+1 else e[p[i]][p[j]])
                              for i,j in combinations(range(6),2)]
                        s.add_clause([l for l in ls if l!=-tr])
                    else:
                        if fresh(G,seen):
                            assert evades(G,8191,2)
                            C["distinct fold-free cores"] += 1
                            for D in (5,6):
                                ok = [m for m in masks(G,D) if evades(ext(G,m),8191,2)]
                                c = outer[d,D]
                                c["cores"] += 1
                                c["surviving individual masks"] += len(ok)
                                if ok and fits(G,ok,D):
                                    c["capacity survives"] += 1
                                    print("AMBIENT SURVIVOR: degree, core, masks",D,G,ok,flush=True)
                        s.add_clause([(-l if l in model else l) for i,j in combinations(range(13),2)
                                      if abs(l:=e[i][j])!=tr])
                if monotonic()-start>267 or monotonic()-t0>2.8:
                    pending.append((case,"group budget",K,ms))
                    break
print("Core search by internal degree:",{k:dict(v) for k,v in stats.items()})
print("Attachment search (internal, ambient degree):",{k:dict(v) for k,v in outer.items()})
print("Unfinished:",len(pending),"first 12:",pending[:12],flush=True)
```
