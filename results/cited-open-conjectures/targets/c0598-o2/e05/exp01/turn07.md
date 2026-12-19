```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# H is a fold-free 13-vertex component of G-N[v]. Start with the cases
# Delta(H)=5,6, for which deleting a maximum-degree closed neighborhood
# leaves at most seven vertices. Distinguish Delta(H) from Delta(G).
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

def copwin(A,m):
    while m & (m-1):
        for i in bits(m):
            if any(not ((A[i] | 1<<i) & m & ~(A[j] | 1<<j)) for j in bits(A[i]&m)):
                m ^= 1<<i
                break
        else:
            return False
    return True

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

# Bit position m represents attaching one vertex with neighborhood m.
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
    return F, [F//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]

@lru_cache(None)
def subsets(n,k):
    return [(ss,tuple((i,1<<j) for i,j in combinations(ss,2))) for ss in combinations(range(n),k)]

@lru_cache(12000)
def bad(n,ss,c):
    F,pos = tables(n)
    out = 0
    for t in pat[len(ss)][c]:
        u = F
        for j,i in enumerate(ss):
            u &= pos[i] if t>>j & 1 else F^pos[i]
        out |= u
    return out

def rooted_masks(A):
    n = len(A)
    ok = tables(n)[0] & ~1
    for k in (4,5):
        for ss,pairs in subsets(n,k):
            c = sum(1<<j for j,(i,b) in enumerate(pairs) if A[i]&b)
            if c in pat[k]:
                ok &= ~bad(n,ss,c)
    return ok

def fp2(A,H):
    B = np.array([a | 1<<i for i,a in enumerate(A)],dtype=np.uint16)
    S = np.uint16(H) & ~(B[:,None] | B[None,:])
    N = [list(bits(int(b))) for b in B]
    ix = np.array(sum(N,[]))
    off = np.array([sum(map(len,N[:i])) for i in range(len(N))])
    def tab(B):
        a = [0]
        for b in B:
            a += [int(b)|x for x in a]
        return np.array(a,dtype=np.uint16)
    lo,hi = tab(B[:7]),tab(B[7:])
    while S.all():
        reach = lo[S&127] | hi[S>>7]
        q = np.bitwise_and.reduceat(reach[ix,:],off,axis=0)
        T = S & np.bitwise_and.reduceat(q[:,ix],off,axis=1)
        if np.array_equal(T,S):
            return True
        S = T
    return False

def fits(G,ms,d):
    cap = tuple(d-a.bit_count() for a in G)
    rows = sorted((tuple(bits(m)) for m in ms),key=len)
    @lru_cache(20000)
    def rec(j,k,c):
        if not k:
            return True
        for t in range(j,len(rows)):
            r = rows[t]
            if k*len(r)>sum(c):
                break
            if all(c[i] for i in r):
                a = list(c)
                for i in r:
                    a[i] -= 1
                if rec(t,k-1,tuple(a)):
                    return True
        return False
    return rec(0,d,cap)

def build(d,K,cc):
    n,h = 13,len(K)
    X = list(range(h,n-1))
    root = n-1
    assert len(X)==d
    masks = [m for m in bits(rooted_masks(K)) if m.bit_count()<d and
             all(K[i].bit_count()<d for i in bits(m))]
    union = 0
    for m in masks:
        union |= m
    if any(not (union & c) for c in cc):
        return
    for i in range(h):
        for j in range(h):
            if i!=j and not (K[i] & ~(K[j] | 1<<j)):
                if not any((m>>i & 1) and not (m>>j & 1) for m in masks):
                    return
    if not fits(K,masks,d):
        return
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
        w = [pool.id() for _ in masks]
        add(*w)
        for t,m in zip(w,masks):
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
                if not src:
                    continue
                mid = pool.id()
                for w,step in src:
                    add(-w,-step,mid)
                for b in range(n):
                    if j==b or e[j][b]!=-tr:
                        add(-mid,-tr if j==b else -e[j][b],reach[a,b][r])
    return s,tr,e

cases = []
for ai,g in enumerate(nx.graph_atlas_g()):
    h = len(g)
    d = 12-h
    if d not in (5,6):
        continue
    K = tuple(sum(1<<j for j in g[i]) for i in range(h))
    if not all(K) or max(map(int.bit_count,K))>d or p6(K):
        continue
    cc = tuple(components(K,(1<<h)-1))
    if any(not copwin(K,c) for c in cc):
        cases.append((d,ai,K,cc))
cases.sort(key=lambda t:(-t[0],t[1]))
print("13-vertex fold-free cores; rooted atlas cases:",dict(Counter(d for d,*_ in cases)),flush=True)
done,pre,pending = Counter(),Counter(),[]
byamb = defaultdict(Counter)
seen = defaultdict(list)
hard = []
start = monotonic()

def record(G,d):
    g = nx.empty_graph(13)
    g.add_edges_from((i,j) for i,j in combinations(range(13),2) if G[i]>>j & 1)
    key = (tuple(sorted(dict(g.degree()).values())),tuple(sorted(nx.triangles(g).values())))
    if any(nx.is_isomorphic(g,g0) for g0 in seen[key]):
        return
    seen[key].append(g)
    assert nx.is_connected(g) and fp2(G,8191)
    deg = [a.bit_count() for a in G]
    survive = []
    for m in bits(rooted_masks(G)):
        if m.bit_count()>5 or any(deg[i]>=6 for i in bits(m)):
            continue
        if all(copwin(G,c) for c in components(G,8191^m)):
            continue
        if fp2(ext(G,m),8191):
            survive.append(m)
    for D in (5,6):
        if d>D:
            continue
        C = byamb[d,D]
        C["cores"] += 1
        ms = [m for m in survive if m.bit_count()<D and all(deg[i]<D for i in bits(m))]
        C["individual masks"] += len(ms)
        if not ms:
            C["no masks"] += 1
        elif not fits(G,ms,D):
            C["capacity excludes"] += 1
        else:
            C["capacity survives"] += 1
            hard.append((D,G,ms))
            print("REBUILD: ambient degree, core adjacency bitmasks, allowed neighbor masks:",
                  D,G,ms,flush=True)

for d,ai,K,cc in cases:
    if monotonic()-start>256:
        pending.append((d,ai,"unstarted"))
        continue
    params = build(d,K,cc)
    if params is None:
        pre[d] += 1
        continue
    s,tr,e = params
    t0 = monotonic()
    with s:
        while True:
            s.conf_budget(1400)
            ans = s.solve_limited()
            if ans is False:
                done[d] += 1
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
                    record(G,d)
                    s.add_clause([(-l if l in model else l) for i,j in combinations(range(13),2)
                                  if abs(l:=e[i][j])!=tr])
            if monotonic()-start>256 or monotonic()-t0>2.7:
                pending.append((d,ai,"budget"))
                break
print("Structurally impossible:",dict(pre),"SAT-exhausted:",dict(done),"unfinished:",pending)
print("Results by (core maximum degree, ambient maximum degree):",
      {k:dict(v) for k,v in byamb.items()})
print("Capacity survivors:",len(hard),flush=True)
```
