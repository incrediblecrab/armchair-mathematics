```python
from collections import Counter
from functools import cache

def digits(s):
    return tuple(map(int, s))

def show(word):
    return ''.join(map(str, word))

def model(A):
    r = len(A)
    identity = tuple(int(i == j) for i in range(r) for j in range(r))

    @cache
    def step(M, i):
        # Right multiplication by s_i: column j loses A[i,j] times column i.
        return tuple(M[k*r+j] - A[i][j]*M[k*r+i]
                     for k in range(r) for j in range(r))

    def ascent(M, i):
        return all(M[k*r+i] >= 0 for k in range(r))

    def evaluate(word):
        M = identity
        for i in word:
            M = step(M, i)
        return M

    def interval_graph(top):
        rep = {identity: ()}
        prefix = identity
        for i in top:
            assert ascent(prefix, i), "top word is not reduced"
            prefix = step(prefix, i)
            for M, word in list(rep.items()):
                if ascent(M, i):
                    N, candidate = step(M, i), word + (i,)
                    if N not in rep or candidate < rep[N]:
                        rep[N] = candidate
        assert rep[prefix] == top

        adj = {v: set() for v in rep}
        for v, word in rep.items():
            # Strong exchange: retain deletion products even when not reduced.
            down = {evaluate(word[:i] + word[i+1:]) for i in range(len(word))}
            assert len(down) == len(word)
            for u in down:
                assert u in rep and len(rep[u]) < len(word)
                adj[v].add(u)
                adj[u].add(v)
        return rep, adj

    return evaluate, interval_graph

A = ((2, 0, -1), (0, 2, -3), (-1, -1, 2))
w = digits("12120121201212012121")
x = digits("20120121201212")
ev, graph = model(A)
rep, adj = graph(w)
X = ev(x)
up = {y for y in adj[X] if len(rep[y]) > len(rep[X])}
print("G2: interval size, top length, source length, source degree:",
      len(rep), len(w), len(rep[X]), len(adj[X]))
print("All upward neighbors (one reduced word, length, degree):")
for y in sorted(up, key=lambda y: (len(rep[y]), rep[y])):
    print(show(rep[y]), len(rep[y]), len(adj[y]))
logged = {ev(digits(s)) for s in ("201201201201212", "212012012012012")}
print("Logged pair equals the set of positive upward neighbors:",
      logged == {y for y in up if len(adj[y]) > len(w)})

# Independently enumerate product intervals with the block Cartan matrix.
B = tuple(row + (0, 0) for row in A) + ((0, 0, 0, 2, -2), (0, 0, 0, -2, 2))
pev, pgraph = model(B)
for n in (0, 1, 2, 7, 8):
    top = w + tuple(3 + i % 2 for i in range(n))
    pr, pa = pgraph(top)
    src = pev(x)
    ups = [y for y in pa[src] if len(pr[y]) > len(pr[src])]
    hist = Counter(len(pa[y]) for y in ups)
    mismatches = sum(len(pa[v]) - len(top) !=
                     len(adj[ev(tuple(i for i in word if i < 3))]) - len(w)
                     for v, word in pr.items())
    print("n =", n, "|I| =", len(pr), "d(x) =", len(pa[src]),
          "upward degree histogram =", dict(sorted(hist.items())),
          "E =", sum(len(pa[y]) - len(top) for y in ups),
          "vertices disagreeing with inherited defect =", mismatches)
```
