```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict, deque
from hashlib import sha256
from pysat.solvers import Glucose4

R = (1, 1, 2, 3)
words = [w for w in product(range(4), repeat=5)
         if all(w[i] != w[j] or min(j-i, 5-j+i) > R[w[i]]
                for i, j in combinations(range(5), 2))]
assert len(words) == 80

def inv(p):
    q = [0]*len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)

def inputs():
    for m in (2, 3, 5):
        h = tuple(range(m+1))
        swap = (m,) + h[1:m] + (0,)
        shift = [tuple((t+k) % m for t in range(m)) + (m,) for k in range(m)]
        for a in product(range(m), repeat=4):
            if 0 in a and any(a):
                yield f"S{m}", ''.join(map(str, a)), (swap,) + tuple(shift[k] for k in a)
    q = [tuple((t+k) % 4 for t in range(4)) for k in range(4)] + [(1,0,2,3)]
    for a in permutations(range(5)):
        yield "F4", ''.join(map(str, a)), tuple(q[k] for k in a)
    q = [tuple(range(5)), (1,2,3,4,0), (1,0,3,4,2)]
    for a in sorted(set(permutations((0,0,0,1,2)))):
        yield "P5", ''.join(map(str, a)), tuple(q[k] for k in a)
    q = [tuple((j+1)%5 if t == j else j if t == (j+1)%5 else t
               for t in range(5)) for j in range(5)]
    for a in permutations(range(5)):
        yield "T5", ''.join(map(str, a)), tuple(q[k] for k in a)

# With spoke zero normalized to the identity, rooted traversal canonicalizes
# simultaneous sheet relabelling. Slopes +/-2 exchange the two Petersen rims.
@lru_cache(None)
def rooted_key(P):
    n = len(P[0])
    f = inv(P[0])
    Q = [tuple(f[x] for x in p) for p in P]
    candidates = []
    for root in range(n):
        order = [root]
        label = {root: 0}
        for v in order:
            for p in Q:
                u = p[v]
                if u not in label:
                    label[u] = len(order)
                    order.append(u)
        assert len(order) == n
        candidates.append(bytes(label[p[v]] for p in Q for v in order))
    return min(candidates)

def marked_key(P):
    return min(rooted_key(tuple((inv(P[(a+b*j)%5]) if b in (2,3)
                                else P[(a+b*j)%5]) for j in range(5)))
               for a in range(5) for b in (1,4,2,3))

def graph(P):
    n = len(P[0])
    N = 10*n
    g = [set() for _ in range(N)]
    def edge(u,v):
        assert u != v and v not in g[u]
        g[u].add(v)
        g[v].add(u)
    for r in range(2*n):
        for j in range(5):
            edge(5*r+j, 5*r+(j+1)%5)
    for j,p in enumerate(P):
        for t,u in enumerate(p):
            edge(5*t+j, 5*(n+u)+(3*j)%5)
    assert all(len(s) == 3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)

# Also identify any isomorphisms which do not preserve the chosen cover.
def unmarked_key(g):
    N = len(g)
    def visit(cells):
        while True:
            col = [0]*N
            for i,cell in enumerate(cells):
                for v in cell:
                    col[v] = i
            new = []
            for cell in cells:
                bins = defaultdict(list)
                for v in cell:
                    bins[tuple(sorted(col[u] for u in g[v]))].append(v)
                new.extend(bins[k] for k in sorted(bins))
            if len(new) == len(cells):
                break
            cells = new
        if len(cells) == N:
            return bytes(x for cell in cells for x in sorted(col[u] for u in g[cell[0]]))
        i = min((i for i,c in enumerate(cells) if len(c)>1),
                key=lambda i: (len(cells[i]), i))
        cell = cells[i]
        return min(visit(cells[:i] + [[v],[u for u in cell if u != v]] + cells[i+1:])
                   for v in cell)
    return visit([list(range(N))])

def distances(g):
    D = []
    for v in range(len(g)):
        d = [-1]*len(g)
        d[v] = 0
        q = deque([v])
        while q:
            u = q.popleft()
            for t in g[u]:
                if d[t] < 0:
                    d[t] = d[u]+1
                    q.append(t)
        assert -1 not in d
        D.append(d)
    return D

def solve(g):
    N = len(g)
    D = distances(g)
    def x(v,c):
        return 1+4*v+c
    cnf = []
    for v in range(N):
        cnf.extend([[-x(v,a),-x(v,b)] for a,b in combinations(range(4),2)])
    for u,v in combinations(range(N),2):
        for c,r in enumerate(R):
            if D[u][v] <= r:
                cnf.append([-x(u,c),-x(v,c)])
    # Exactly one word per rim: distinct words disagree at some vertex.
    # Shared vertex-colour literals factor the complete pattern join.
    selectors = []
    for t in range(N//5):
        row = []
        for k,w in enumerate(words):
            if any(w[i] == w[j] and D[5*t+i][5*t+j] <= R[w[i]]
                   for i,j in combinations(range(5),2)):
                continue
            y = 4*N+80*t+k+1
            row.append(y)
            cnf.extend([[-y,x(5*t+j,c)] for j,c in enumerate(w)])
        cnf.append(row)
        selectors.append(row)
    with Glucose4(bootstrap_with=cnf) as sat:
        if not sat.solve():
            return None
        pos = set(k for k in sat.get_model() if k>0)
        s = tuple(next(c for c in range(4) if x(v,c) in pos) for v in range(N))
        assert all(s[u] != s[v] or D[u][v] > R[s[u]]
                   for u,v in combinations(range(N),2))
        witness = ' '.join(''.join(map(str,s[t:t+5])) for t in range(0,N,5))
        # Diagnostic only, after the unrestricted solve: exact number of
        # first-outer-rim words which extend with all other rims unrestricted.
        ext = sum(sat.solve(assumptions=[y]) for y in selectors[0])
        return witness, ext

raw = Counter()
marked = {}
for fam,par,P in inputs():
    raw[fam] += 1
    k = marked_key(P)
    if k not in marked:
        marked[k] = [fam,par,P,Counter()]
    marked[k][3][fam] += 1
unmarked = {}
for fam,par,P,cnt in marked.values():
    g = graph(P)
    k = unmarked_key(g)
    if k not in unmarked:
        unmarked[k] = [fam,par,g,Counter()]
    unmarked[k][3].update(cnt)
print("RAW", dict(raw), "MARKED", len(marked), "UNMARKED", len(unmarked), flush=True)
certs = []
stats = defaultdict(list)
for fam,par,g,cnt in unmarked.values():
    ans = solve(g)
    if ans is None:
        print("UNRESTRICTED UNSAT: investigate", fam, par, dict(cnt), flush=True)
        continue
    w,ext = ans
    for f in cnt:
        stats[f].append((cnt[f],ext))
    line = f"{fam} {par} {dict(cnt)} ext={ext} | {w}"
    certs.append(line)
    print(line, flush=True)
for f,rows in stats.items():
    print("SUMMARY",f,"labelled",sum(n for n,_ in rows),"orbits",len(rows),
          "extendible-first-rim histogram (orbits)",dict(sorted(Counter(e for _,e in rows).items())))
print("SAT-RECORDS",len(certs),"SHA256",sha256('\n'.join(certs).encode()).hexdigest())
```
