```python
from itertools import combinations, permutations, product
from collections import Counter, deque
from math import factorial, prod
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import base64, zlib

rng = Random(11232026)
start = monotonic()
R = (1, 1, 2, 3)
D5 = tuple(tuple((a + s*i) % 5 for i in range(5))
           for a in range(5) for s in (1, -1))

def canon(w):
    return min(tuple(w[i] for i in g) for g in D5)

def cycle_edges(k):
    return [(5*b+i, 5*b+(i+1)%5) for b in range(k) for i in range(5)]

def distances(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    out = []
    for u in range(n):
        d = [n+1]*n
        d[u] = 0
        queue = deque([u])
        while queue:
            x = queue.popleft()
            for y in adj[x]:
                if d[y] == n+1:
                    d[y] = d[x]+1
                    queue.append(y)
        out.append(d)
    return out

def colouring_cnf(d):
    n = len(d)
    clauses = []
    for v in range(n):
        row = [4*v+c+1 for c in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
    for u,v in combinations(range(n),2):
        for c,r in enumerate(R):
            if d[u][v] <= r:
                clauses.append([-(4*u+c+1), -(4*v+c+1)])
    return clauses

def get_colouring(cnf, n, h=None):
    extra = [] if h is None else CardEnc.atmost(
        lits=[4*v+c+1 for v in range(n) for c in (2,3)],
        bound=h, top_id=4*n, encoding=EncType.seqcounter).clauses
    with Solver(name='g4', bootstrap_with=cnf+extra) as s:
        if not s.solve():
            return None
        m = set(s.get_model())
        return tuple(next(c for c in range(4) if 4*v+c+1 in m) for v in range(n))

def prove_obstruction(k, M):
    edges = sorted(tuple(sorted(e)) for e in cycle_edges(k)+list(M))
    n = 5*k
    d = distances(n, edges)
    assert len(set(edges)) == 3*n//2 and max(map(max,d)) < n
    assert all(sum(x == 1 for x in row) == 3 for row in d) and n != 10
    cnf = colouring_cnf(d)
    print("CANDIDATE k =", k, "edges =", edges, flush=True)
    with Solver(name='g3', bootstrap_with=cnf, with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    added = []
    with Solver(name='m22', bootstrap_with=cnf) as check:
        for line in list(proof)+['0']:
            if line.startswith('d'):
                continue
            ls = list(map(int,line.split()))
            assert ls[-1] == 0
            clause = ls[:-1]
            ok,_ = check.propagate(assumptions=[-x for x in clause])
            assert not ok, ("non-RUP proof line", line)
            added.append(line)
            if not clause:
                break
            check.add_clause(clause)
    assert added[-1].strip() == '0'
    blob = base64.b85encode(zlib.compress(('\n'.join(added)+'\n').encode(),9)).decode()
    print("CHECKED RUP; variables, original clauses, proof additions =",
          4*n, len(cnf), len(added), "zlib+base85 proof =", blob, flush=True)
    raise SystemExit

def run_quotient(q):
    k, n = len(q), 5*len(q)
    assert all(sum(row)==5 for row in q)
    autos = [p for p in permutations(range(k))
             if all(q[i][j]==q[p[i]][p[j]] for i,j in combinations(range(k),2))]
    words = []
    for row in q:
        w = [j for j,t in enumerate(row) for _ in range(t)]
        words.append(sorted({canon(a) for a in set(permutations(w))}))
    actions = [{w:canon(tuple(p[j] for j in w)) for ws in words for w in ws}
               for p in autos]
    cycles = cycle_edges(k)
    cases = exhausted = tested = symblocks = universal = 0
    hist = Counter()
    best = (-1,None,None)
    for W in product(*words):
        stab = []
        for p,act in zip(autos,actions):
            T = [None]*k
            for b in range(k):
                T[p[b]] = act[W[b]]
            if tuple(T) < W:
                break
            if tuple(T) == W:
                stab.append(p)
        else:
            cases += 1
            E = [(u,v) for u,v in combinations(range(n),2)
                 if W[u//5][u%5]==v//5 and W[v//5][v%5]==u//5]
            inc = [[] for _ in range(n)]
            for e,(u,v) in enumerate(E,1):
                inc[u].append((e,v))
                inc[v].append((e,u))
            matchcnf = []
            for row in inc:
                vs = [e for e,_ in row]
                matchcnf.append(vs)
                matchcnf.extend([-a,-b] for a,b in combinations(vs,2))
            doubles = set()
            for i,j in cycles:
                for a,u in inc[i]:
                    for b,v in inc[j]:
                        if u != v:
                            doubles.add((min(a,b),max(a,b),min(u,v),max(u,v)))
            trans = []
            for p in stab:
                choices = []
                for b in range(k):
                    choices.append([g for g in D5 if all(
                        W[p[b]][g[i]] == p[W[b][i]] for i in range(5))])
                trans.append((p,choices))
            envelope = colouring_cnf(distances(n,cycles+E))
            nextvar = len(E)
            aux = {}
            with Solver(name='m22', bootstrap_with=matchcnf) as master:
                while master.solve():
                    if monotonic()-start > 263:
                        print("CUTOFF quotient", q, "completed fixed-word cases", exhausted,
                              "models checked", tested, "minimum-high histogram", dict(hist),
                              "hardest (minimum, matching, colouring)", best, flush=True)
                        return False
                    mod = set(master.get_model())
                    M = [e for a,e in enumerate(E,1) if a in mod]
                    assert sorted(x for e in M for x in e)==list(range(n))
                    d = distances(n,cycles+M)
                    assert max(map(max,d)) < n
                    cnf = colouring_cnf(d)
                    col = get_colouring(cnf,n)
                    if col is None:
                        prove_obstruction(k,M)
                    for h in range(k,sum(c>=2 for c in col)):
                        y = get_colouring(cnf,n,h)
                        if y is not None:
                            col = y
                            break
                    h = sum(c>=2 for c in col)
                    if len(E)>len(M):
                        y = get_colouring(envelope,n,h)
                        if y is not None:
                            col = y
                            universal += 1
                    assert sum(c>=2 for c in col)==h
                    assert all(col[u]!=col[v] or d[u][v]>R[col[u]]
                               for u,v in combinations(range(n),2))
                    tested += 1
                    hist[h] += 1
                    if h>best[0]:
                        best = (h,M,''.join('ABCD'[c] for c in col))
                    images = {col}
                    for _ in range(24):
                        p,choices = rng.choice(trans)
                        t = [None]*n
                        for b in range(k):
                            g = rng.choice(choices[b])
                            for i in range(5):
                                t[5*p[b]+g[i]] = col[5*b+i]
                        images.add(tuple(t))
                    for t in [col]+sorted(images-{col}):
                        clearance = [[min((min((i-v%5)%5,(v%5-i)%5)
                                               for i in range(5) if t[5*(v//5)+i]==c),
                                              default=9) for c in range(4)] for v in range(n)]
                        single = {a for a,(u,v) in enumerate(E,1)
                                  if any(clearance[u][c]+1+clearance[v][c]<=R[c]
                                         for c in range(4))}
                        pairs = {(a,b) for a,b,u,v in doubles if t[u]==t[v]==3
                                 and a not in single and b not in single}
                        if t==col:
                            assert not single.intersection(mod)
                            assert not any(a in mod and b in mod for a,b in pairs)
                        clause = sorted(single)
                        for a,b in sorted(pairs):
                            if (a,b) not in aux:
                                nextvar += 1
                                aux[a,b] = nextvar
                                master.add_clause([-nextvar,a])
                                master.add_clause([-nextvar,b])
                                master.add_clause([nextvar,-a,-b])
                            clause.append(aux[a,b])
                        master.add_clause(clause)
                        symblocks += 1
                        if not clause:
                            break
            exhausted += 1
            continue
        continue
    labelled = (factorial(k)//len(autos))*factorial(5)**k//prod(
        factorial(q[i][j]) for i,j in combinations(range(k),2))
    print("MATCHING UNSAT in every case; quotient", q,
          "labelled matchings covered", labelled, "fixed-word cases", exhausted,
          "models checked", tested, "blockers", symblocks, "envelope witnesses", universal,
          "minimum-high histogram of tested models", dict(sorted(hist.items())),
          "sharp worst minimum & example (M, colours)", best, flush=True)
    return True

for x,y,z in [(4,1,0),(3,2,0),(3,1,1),(2,2,1)]:
    q = ((0,x,y,z),(x,0,z,y),(y,z,0,x),(z,y,x,0))
    if not run_quotient(q):
        raise SystemExit
print("k=4 EXHAUSTED: opposite quotient multiplicities must be equal, and",
      "(5,0,0) is disconnected; the other four sorted partitions were covered.",flush=True)

for a,b in [(4,1),(3,2)]:
    q = [[0]*6 for _ in range(6)]
    for i in range(6):
        j = (i+1)%6
        q[i][j] = q[j][i] = (a,b)[i%2]
    if not run_quotient(tuple(map(tuple,q))):
        break
print("k=6 first pass restricted to alternating-multiplicity hexagon quotients;",
      "no exhaustion claim for k=6 as a whole.", flush=True)
```
