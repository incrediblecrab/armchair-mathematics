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

# Complete the unrestricted order-13 core test. The internal degrees 3,4
# were exhausted in turn 8. Degrees >=9 leave at most three vertices
# after guarding a maximum-degree vertex, so cannot require three cops.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def ext(A,m):
    n = len(A)
    return tuple(a | (((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def parts(A,m):
    while m:
        c = t = m & -m
        while t:
            z = 0
            for i in bits(t):
                z |= A[i]
            t = z&m&~c
            c |= t
        yield c
        m ^= c

def path6(A):
    def go(p,free):
        x = p[-1]
        opts = free&A[x]
        if len(p)==5:
            return p+(next(bits(opts)),) if opts else None
        for j in bits(opts):
            q = go(p+(j,),free&~A[x])
            if q:
                return q
    for i in range(len(A)):
        q = go((i,),((1<<len(A))-1)^(1<<i))
        if q:
            return q

def easy(A,m):
    while True:
        edge = False
        for i in bits(m):
            nbr = A[i]&m
            if nbr:
                edge = True
                if any(not ((nbr|1<<i)&~(A[j]|1<<j)) for j in bits(nbr)):
                    m ^= 1<<i
                    break
        else:
            return not edge

def one(A,H):
    B = tuple(a|1<<i for i,a in enumerate(A))
    S = [H & ~b for b in B]
    while all(S):
        Q = []
        for m in S:
            u = 0
            for i in bits(m):
                u |= B[i]
            Q.append(u)
        T = []
        for m,b in zip(S,B):
            for d in bits(b):
                m &= Q[d]
            T.append(m)
        if T==S:
            return True
        S = T
    return False

def two(A,H):
    B = np.array([a|1<<i for i,a in enumerate(A)],dtype=np.uint16)
    S = np.uint16(H) & ~(B[:,None]|B[None,:])
    ix = np.array([i for b in B for i in bits(int(b))])
    off = np.cumsum([0]+[int(b).bit_count() for b in B[:-1]])
    def tab(bs):
        row = [0]
        for b in bs:
            row += [t|int(b) for t in row]
        return np.array(row,dtype=np.uint16)
    lo,hi = tab(B[:7]),tab(B[7:])
    while S.all():
        R = lo[S&127]|hi[S>>7]
        Q = np.bitwise_and.reduceat(R[ix,:],off,axis=0)
        T = S & np.bitwise_and.reduceat(Q[:,ix],off,axis=1)
        if np.array_equal(T,S):
            return True
        S = T
    return False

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

@lru_cache(35000)
def bad(n,ss,c):
    F,pos = tables(n)
    out = 0
    for t in pat[len(ss)][c]:
        u = F
        for j,i in enumerate(ss):
            u &= pos[i] if t>>j&1 else F^pos[i]
        out |= u
    return out

def masks(A):
    n = len(A)
    ok = tables(n)[0] & ~1
    for k in (4,5):
        for ss,pairs in subsets(n,k):
            c = sum(1<<j for j,(i,b) in enumerate(pairs) if A[i]&b)
            if c in pat[k]:
                ok &= ~bad(n,ss,c)
    return list(bits(ok))

def build(d,K,cc,ms):
    n,h = 13,len(K)
    X = list(range(h,n-1))
    pool = IDPool()
    tr = pool.id()
    s = Solver(name="g4",bootstrap_with=[[tr]])
    def add(*ls):
        if tr not in ls:
            s.add_clause([l for l in ls if l!=-tr])
    @lru_cache(None)
    def both(a,b):
        if a==-b or -tr in (a,b):
            return -tr
        if a==tr or a==b:
            return b
        if b==tr:
            return a
        t = pool.id()
        add(-t,a)
        add(-t,b)
        return t
    E = [[-tr]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a = ((tr if K[i]>>j&1 else -tr) if j<h else
             (tr if i in X else -tr) if j==n-1 else pool.id())
        E[i][j] = E[j][i] = a
    for row in E:
        ls = [a for a in row if abs(a)!=tr]
        lo,hi = 2-row.count(tr),d-row.count(tr)
        if lo>len(ls) or hi<0:
            add()
        else:
            if lo>0:
                s.append_formula(CardEnc.atleast(ls,lo,vpool=pool,encoding=EncType.seqcounter).clauses)
            if hi<len(ls):
                s.append_formula(CardEnc.atmost(ls,hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    for c in cc:
        add(*(E[x][i] for x in X for i in bits(c)))
    last = None
    for x in X:
        w = [pool.id() for _ in ms]
        add(*w)
        pref = []
        for t,m in zip(w,ms):
            for i in range(h):
                add(-t,E[x][i] if m>>i&1 else -E[x][i])
            a = pool.id()
            add(-t,a)
            if pref:
                add(-pref[-1],a)
                add(-a,t,pref[-1])
            else:
                add(-a,t)
            pref.append(a)
        if last is not None:
            for a,b in zip(last,pref):
                add(-b,a)
        last = pref
    for i in range(n):
        for j in range(n):
            if i!=j:
                add(*(both(E[i][r],-E[j][r]) for r in range(n) if r not in (i,j)))
    if not s.solve():
        s.delete()
        return
    safe,reach = {},{}
    for i,j in combinations_with_replacement(range(n),2):
        row = []
        for r in range(n):
            if r in (i,j) or tr in (E[i][r],E[j][r]):
                row.append(-tr)
            else:
                b = pool.id()
                add(-b,-E[i][r])
                add(-b,-E[j][r])
                row.append(b)
        safe[i,j] = safe[j,i] = row
        add(*row)
        out = []
        for r in range(n):
            w = pool.id()
            add(-w,row[r],*(both(E[r][q],row[q]) for q in range(n) if q!=r))
            out.append(w)
        reach[i,j] = reach[j,i] = out
    for a in range(n):
        for j in range(n):
            for r in range(n):
                src = [(safe[i,j][r],tr if i==a else E[i][a])
                       for i in range(n) if safe[i,j][r]!=-tr and (i==a or E[i][a]!=-tr)]
                if src:
                    mid = pool.id()
                    for w,step in src:
                        add(-w,-step,mid)
                    for b in range(n):
                        if j==b or E[j][b]!=-tr:
                            add(-mid,-tr if b==j else -E[j][b],reach[a,b][r])
    return s,tr,E

seen = defaultdict(list)
stats = defaultdict(Counter)
exceptions = []
def record(G,d):
    nr = len(G)
    g = nx.empty_graph(nr)
    g.add_edges_from((i,j) for i,j in combinations(range(nr),2) if G[i]>>j&1)
    key = (tuple(sorted(dict(g.degree()).values())),tuple(sorted(nx.triangles(g).values())))
    if any(nx.is_isomorphic(g,g0) for g0 in seen[key]):
        return
    seen[key].append(g)
    F = (1<<nr)-1
    assert nx.is_connected(g) and two(G,F) and not path6(G)
    C = stats[d]
    C["distinct hard cores"] += 1
    good = []
    root = ext(G,0)
    for m in masks(G):
        C["compatible single attachments"] += 1
        if not easy(G,F^m) and two(ext(root,m|1<<nr),F):
            good.append(m)
    C["surviving masks"] += len(good)
    transfer = []
    for i,j in combinations(range(nr),2):
        cm = (1<<i)|(1<<j)
        J = F & ~(cm|G[i]|G[j])
        if easy(G,J) and all(z&cm or not (z&J) for z in good):
            transfer.append((i,j))
    if not good:
        C["no dangerous attachment"] += 1
    elif transfer:
        C["universal guard-transfer win"] += 1
    else:
        exceptions.append((G,good))
    print("Core adjacency, masks, first transfer:",G,good,transfer[:1],flush=True)

start = monotonic()
pending = []
out = defaultdict(Counter)
cases = []
for ai,g in enumerate(nx.graph_atlas_g()):
    h = len(g)
    d = 12-h
    if not 5<=d<=8:
        continue
    K = tuple(sum(1<<j for j in g[i]) for i in range(h))
    if not all(K) or max(map(int.bit_count,K))>d or path6(K):
        continue
    cc = tuple(parts(K,(1<<h)-1))
    hard = tuple(c for c in cc if not easy(K,c))
    if hard:
        cases.append((d,ai,K,cc,hard))
for d,ai,K,cc,hard in reversed(cases):
    if monotonic()-start>261:
        pending.append((d,ai,"unstarted"))
        continue
    ms0 = [m for m in masks(K) if m.bit_count()<d and all(K[i].bit_count()<d for i in bits(m))]
    groups = {tuple(m for m in ms0 if one(ext(K,m),c)) for c in hard}
    for ms in sorted(groups):
        if any(not any(m&c for m in ms) for c in cc) or any(
            i!=j and not (K[i]&~(K[j]|1<<j)) and
            not any(m>>i&1 and not (m>>j&1) for m in ms)
            for i in range(len(K)) for j in range(len(K))):
            out[d]["domain-pruned groups"] += 1
            continue
        par = build(d,K,cc,ms)
        if par is None:
            out[d]["structurally UNSAT groups"] += 1
            continue
        sol,tr,E = par
        t0 = monotonic()
        with sol:
            while True:
                sol.conf_budget(1800)
                ans = sol.solve_limited()
                if ans is False:
                    out[d]["game/P6-exhausted groups"] += 1
                    break
                if ans is True:
                    model = set(sol.get_model())
                    G = tuple(sum(1<<j for j,a in enumerate(row) if a in model) for row in E)
                    p = path6(G)
                    if p:
                        ls = [(-E[p[i]][p[j]] if j==i+1 else E[p[i]][p[j]])
                              for i,j in combinations(range(6),2)]
                        sol.add_clause([a for a in ls if a!=-tr])
                    else:
                        record(G,d)
                        sol.add_clause([(-a if a in model else a) for i,j in combinations(range(13),2)
                                        if abs(a:=E[i][j])!=tr])
                if monotonic()-t0>5 or monotonic()-start>261:
                    pending.append((d,ai,"budget"))
                    break
print("Atlas cases by degree:",dict(Counter(d for d,*_ in cases)))
print("Search:",{d:dict(v) for d,v in out.items()},"unfinished:",pending)
print("Unrestricted outer results:",{d:dict(v) for d,v in stats.items()})
print("Exceptional 13-vertex residuals:",exceptions,flush=True)
```
