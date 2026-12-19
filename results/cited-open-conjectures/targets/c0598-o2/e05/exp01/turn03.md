```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Exhaust the order-11 cores not covered by the Petersen-extension test.
# A fold would reduce a three-cop core of order 11 to the Petersen graph,
# so only fold-free cores need testing here.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def path6(A):
    def dfs(p, free):
        if len(p) == 6:
            return p
        i = p[-1]
        for j in bits(free & A[i]):
            z = dfs(p+(j,), free & ~A[i])
            if z:
                return z
    for i in range(len(A)):
        z = dfs((i,), ((1 << len(A))-1) ^ (1 << i))
        if z:
            return z

def dismantles(A, m):
    while m & (m-1):
        for i in bits(m):
            if any(not (((A[i] | 1 << i) & m) & ~(A[j] | 1 << j))
                   for j in bits(A[i] & m)):
                m ^= 1 << i
                break
        else:
            return False
    return True

def ext(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i,a in enumerate(A)) + (m,)

def fp(A, k):
    n = len(A)
    B = [a | 1 << i for i,a in enumerate(A)]
    C = list(combinations_with_replacement(range(n),k))
    idx = {c:i for i,c in enumerate(C)}
    S, moves = [], []
    for c in C:
        m = (1 << n)-1
        for i in c:
            m &= ~B[i]
        S.append(m)
        moves.append({idx[tuple(sorted(d))] for d in product(*(bits(B[i]) for i in c))})
    while True:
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
        if T == S:
            return sum(m.bit_count() for m in S), sum(bool(m) for m in S), len(S)
        S = T

atlas = nx.graph_atlas_g()
cases = []
for ai,g in enumerate(atlas):
    h = len(g)
    d = 10-h
    if not 3 <= d <= 6 or max(dict(g.degree()).values(), default=0) > d:
        continue
    A = tuple(sum(1 << j for j in g[i]) for i in range(h))
    cc = [sum(1 << j for j in part) for part in nx.connected_components(g)]
    if not path6(A) and any(not dismantles(A,c) for c in cc):
        cases.append((d,ai,A,cc))
cases.sort(reverse=True)
print("order 11: maximum-degree/root-residue atlas cases:", dict(Counter(d for d,*_ in cases)), flush=True)

def build(d,A,cc):
    n, h = 11, len(A)
    root = 10
    X = list(range(h,10))
    pool = IDPool()
    tr = pool.id()
    s = Solver(name="g4", bootstrap_with=[[tr]])
    def add(*ls):
        if tr not in ls:
            s.add_clause([l for l in ls if l != -tr])
    e = [[-tr]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j < h:
            a = tr if A[i] >> j & 1 else -tr
        elif j == root:
            a = tr if i in X else -tr
        else:
            a = pool.id()
        e[i][j] = e[j][i] = a
    for i in range(n):
        row = e[i]
        unknown = [l for l in row if abs(l) != tr]
        lo,hi = 2-row.count(tr), d-row.count(tr)
        if hi < 0 or lo > len(unknown):
            add()
        else:
            if lo > 0:
                s.append_formula(CardEnc.atleast(unknown,lo,vpool=pool,encoding=EncType.seqcounter).clauses)
            if hi < len(unknown):
                s.append_formula(CardEnc.atmost(unknown,hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    for c in cc:
        add(*(e[x][j] for x in X for j in bits(c)))
    # Sort neighbor masks into the root residue. Discard masks already
    # inducing a P6 with the root or breaking the maximum-degree bound.
    masks = []
    for m in range(1 << h):
        if m.bit_count() >= d or any(A[j].bit_count() >= d for j in bits(m)):
            continue
        if not path6(ext(ext(A,m),1 << h)):
            masks.append(m)
    choices = []
    for x in X:
        w = {m:pool.id() for m in masks}
        add(*w.values())
        for m,b in w.items():
            for j in range(h):
                add(-b,e[x][j] if m >> j & 1 else -e[x][j])
        choices.append(w)
    for w,z in zip(choices,choices[1:]):
        for m in masks:
            for l in masks:
                if l >= m:
                    break
                add(-w[m],-z[l])
    def conj(a,b):
        if a == -tr or b == -tr or a == -b:
            return -tr
        if a == tr or a == b:
            return b
        if b == tr:
            return a
        t = pool.id()
        add(-t,a)
        add(-t,b)
        return t
    # Every ordered pair of distinct vertices has a witness against folding.
    for i in range(n):
        for j in range(n):
            if i != j:
                add(*(conj(e[i][k],-e[j][k]) for k in range(n) if k not in (i,j)))
    C = list(combinations_with_replacement(range(n),2))
    safe, reach = {}, {}
    for c in C:
        i,j = c
        row = []
        for r in range(n):
            if r in c or tr in (e[i][r],e[j][r]):
                b = -tr
            else:
                b = pool.id()
                add(-b,-e[i][r])
                add(-b,-e[j][r])
            row.append(b)
        safe[c] = row
        add(*row)
        reach[c] = []
        for r in range(n):
            w = pool.id()
            add(-w,row[r],*(conj(e[r][q],row[q]) for q in range(n) if q != r))
            reach[c].append(w)
    # A nonempty safe set for every opening, closed under every cop move
    # and some robber reply. Passes are legal for both sides.
    for i,j in C:
        row = safe[i,j]
        for a,b in product(range(n),repeat=2):
            u,v = (tr if a == i else e[i][a]), (tr if b == j else e[j][b])
            if -tr in (u,v) or (a == i and b == j):
                continue
            dst = reach[min(a,b),max(a,b)]
            for r,t in enumerate(row):
                if t != -tr:
                    add(-t,-u,-v,dst[r])
    return s,tr,e

start = monotonic()
done, pending, hits = Counter(), [], {}
for d,ai,A,cc in cases:
    if monotonic()-start > 263:
        pending.append((d,ai,"not started"))
        continue
    s,tr,e = build(d,A,cc)
    t0 = monotonic()
    with s:
        while True:
            s.conf_budget(1800)
            ans = s.solve_limited()
            if ans is None:
                if monotonic()-t0 < 2.0 and monotonic()-start < 263:
                    continue
                pending.append((d,ai,"budget"))
                break
            if not ans:
                done[d] += 1
                break
            model = set(s.get_model())
            G = tuple(sum(1 << j for j in range(11) if e[i][j] in model) for i in range(11))
            p = path6(G)
            if p:
                ls = [(-e[p[i]][p[j]] if j == i+1 else e[p[i]][p[j]])
                      for i,j in combinations(range(6),2)]
                s.add_clause([l for l in ls if l != -tr])
                continue
            key = nx.weisfeiler_lehman_graph_hash(nx.Graph([(i,j) for i,j in combinations(range(11),2) if G[i] >> j & 1]))
            bucket = hits.setdefault(key,[])
            g = nx.Graph([(i,j) for i,j in combinations(range(11),2) if G[i] >> j & 1])
            if all(not nx.is_isomorphic(g,g0) for g0 in bucket):
                bucket.append(g)
                cert = fp(G,2)
                assert cert[1] == cert[2] and nx.is_connected(g)
                print("fold-free P6-free three-or-more-cop core:", G, "fixed point:", cert, flush=True)
            s.add_clause([(-e[i][j] if G[i] >> j & 1 else e[i][j])
                          for i,j in combinations(range(11),2) if abs(e[i][j]) != tr])
            if monotonic()-t0 > 4:
                pending.append((d,ai,"enumeration budget"))
                break
print("Exhausted cases by degree:", dict(done))
print("Unfinished atlas cases:", pending)
print("Distinct fold-free cores found:",sum(map(len,hits.values())),flush=True)
```
