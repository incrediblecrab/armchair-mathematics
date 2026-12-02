```python
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

N, W = 256, 161
ceildiv = lambda a, b: -(-a // b)

print("o c D Xmin hmin forced_signed sign_closed odd_unsigned_min distance_upper co", flush=True)
for o in range(161, 167):
    c, e = N-o, 321-o
    D = 3*c-N
    X = max(0, ceildiv(c-2*D, 3))
    h = 65+ceildiv(X, 2)
    f = e+2*h-N
    L = 2*ceildiv(f, 2)
    # Use the proposed uniform expansion L=50 for the three higher weights.
    bound = sum(min(D, c-r*D)*max(0, 255-50*r)
                for r in range(ceildiv(c, D))) if o >= 164 else None
    if bound is not None:
        assert bound < c*o
    print(o, c, D, X, h, f, L, L//2-7, bound, c*o, flush=True)

def unsigned(x):
    x %= N
    return min(x, N-x)

def ratio(x):
    return min(unsigned(x), unsigned(pow(x, -1, N)))

V = list(range(1, 128, 2))
ratios = sorted({ratio(x) for x in V} - {1})
full = (1 << N)-1

def rot(b, s):
    s %= N
    return ((b << s) & full) | (b >> (N-s))

def check(b, r):
    assert b.bit_count() >= W
    for s in {1, -1, r, -r}:
        assert not (b & rot(b, s) & rot(b, 2*s))

def interval(r):
    for m in (8, 16, 32, 64, 128, 256):
        w = ceildiv(W*m, N)
        for u in range(1, m//2, 2):
            def works(s):
                a = (u*s) % m
                a = min(a, m-a)
                return max(a, m-2*a) <= m-w
            if works(1) and works(r):
                b = sum(1 << j for j in range(N) if (u*j) % m < w)
                check(b, r)
                return b
    return None

def pair_cnf(r):
    cnf = []
    top = N
    def var():
        nonlocal top
        top += 1
        return top

    # Forbid every cyclic progression; negating the step reverses the triple.
    for s in (1, r):
        for j in range(N):
            cnf.append([-1-j, -1-((j+s)%N), -1-((j+2*s)%N)])

    # Thin to exact W and translate to start after a minimum of the
    # partial sums of N*1_J-W. Every prefix then has density >= W/N;
    # in particular position 255 is omitted.
    cnf.append([-256])
    for step in (1, r):
        prev = []
        for i in range(85):
            xs = [1+((255+(3*i+t)*step)%N) for t in (1, 2, 3)]
            u, v = var(), var()
            # Each triple has at most two selections. Its deficit from
            # two is >=1 iff u, and >=2 iff v.
            for x, y in combinations(xs, 2):
                cnf.extend(([x, y, u], [-u, -x, -y]))
            cnf.append(xs+[v])
            cnf.extend([[-v, -x] for x in xs])
            cnf.append([-v, u])

            cap = (29*(i+1))//256 if step == 1 else 9
            cur = [var() for _ in range(min(cap, 2*(i+1)))]
            def imply(t, *premises):
                cnf.append([-p for p in premises]+([cur[t-1]] if t <= len(cur) else []))
            imply(1, u)
            imply(2, v)
            for t, p in enumerate(prev, 1):
                imply(t, p)
                imply(t+1, p, u)
                imply(t+2, p, v)

            if step == 1:
                # The two intermediate prefix inequalities in this block.
                for t, p in enumerate([None]+prev):
                    for length in (1, 2):
                        need = ceildiv(W*(3*i+length), N)-2*i+t
                        head = [] if p is None else [-p]
                        if need > length:
                            cnf.append(head)
                        elif need > 0:
                            for subset in combinations(xs[:length], length-need+1):
                                cnf.append(head+list(subset))
            prev = cur
    return cnf

yes, no, unknown = {}, [], []
for r in ratios:
    b = interval(r)
    if b is not None:
        yes[r] = b
print("interval-certified classes:", sorted(yes), flush=True)

start = monotonic()
for r in ratios:
    if r in yes:
        continue
    with Solver(name="glucose4", bootstrap_with=pair_cnf(r)) as s:
        s.conf_budget(6000)
        res = s.solve_limited()
        if res is True:
            b = sum(1 << (x-1) for x in s.get_model() if 1 <= x <= N)
            check(b, r)
            yes[r] = b
        elif res is False:
            no.append(r)
        else:
            unknown.append(r)
    print("ratio", r, res, "elapsed", round(monotonic()-start, 1), flush=True)

def graph_max(classes):
    G = nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from((a,b) for a,b in combinations(V,2)
                     if ratio(b*pow(a,-1,N)) in classes)
    # Every clique dilates to one through 1.
    C, _ = nx.max_weight_clique(G.subgraph(list(G[1])), weight=None)
    return G.number_of_edges(), sorted(C+[1])

print("YES", sorted(yes), "NO", no, "UNKNOWN", unknown, flush=True)
for name, classes in (("lower", set(yes)), ("upper", set(yes)|set(unknown))):
    edges, C = graph_max(classes)
    print(name, "edges", edges, "omega", len(C), "clique", C, flush=True)
```
