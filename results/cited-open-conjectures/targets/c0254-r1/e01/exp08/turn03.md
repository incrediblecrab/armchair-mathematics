```python
from itertools import combinations
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Search for an all-length certificate: an odd prefix F (sheet 0 marked)
# followed by k copies of a two-sheet block P of total imbalance zero.
def graph(n, e):
    def v(i, side, j):
        return 10*(i % n) + 5*side + j % 5
    socket, core = 10*n, 10*n+1
    adj = [set() for _ in range(core+1)]
    def edge(u, w):
        assert u != w and w not in adj[u]
        adj[u].add(w)
        adj[w].add(u)
    for i in range(n):
        for j in range(5):
            for side, step in enumerate((1, 2)):
                edge(v(i, side, j), v(i, side, j+step))
            x, y = v(i, 0, j), v(i+e[j], 1, j)
            if (i, j) == (0, 0):
                edge(x, socket)
                edge(y, socket)
            else:
                edge(x, y)
    edge(socket, core)
    assert all(len(s) == 3 for s in adj[:-1])
    return adj

def verify(e, word):
    adj = graph(len(word), e)
    colors = [(mask >> j) & 1 for sheet in word for mask in sheet for j in range(5)]
    colors += [1, 1]  # strongly pinned black socket and black core neighbor
    D = 2*sum(colors[:-1]) - len(colors[:-1])
    maxdeg = max(sum(colors[u] == colors[w] for w in adj[u]) for u in range(len(adj)-1))
    return D, maxdeg

def template(e, r, D):
    # Six tail sheets exhibit every ordinary window of length <=4
    # in both phases. Longer tails introduce no new local spoke check.
    n = r+6
    pool = IDPool()
    bits = [[pool.id((i, j)) for j in range(10)] for i in range(r+2)]
    socket, core = pool.id("socket"), pool.id("core")
    def sheet(i):
        return i if i < r else r+(i-r)%2
    ids = [x for i in range(n) for x in bits[sheet(i)]] + [socket, core]
    cnf = [[socket], [core]]
    for u, nbr in enumerate(graph(n, e)[:-1]):
        for a, b in combinations(nbr, 2):
            s = [ids[u], ids[a], ids[b]]
            cnf.extend((s, [-x for x in s]))
    # Each valid pentagon contributes 2 plus its majority bit to |B|.
    maj = []
    for i, row in enumerate(bits):
        for side in range(2):
            p = pool.id(("maj", i, side))
            maj.append(p)
            for x, y, z in combinations(row[5*side:5*side+5], 3):
                cnf.extend(([-x, -y, -z, p], [x, y, z, -p]))
    for lits, bound in ((maj[:2*r], r+(D-1)//2), (maj[2*r:], 2)):
        cnf.extend(CardEnc.equals(lits=lits, bound=bound, vpool=pool).clauses)
    with Glucose4(bootstrap_with=cnf) as sat:
        if not sat.solve():
            return None
        b = set(sat.get_model())
    masks = [tuple(sum(1 << j for j in range(5) if row[5*s+j] in b)
                   for s in (0, 1)) for row in bits]
    return masks[:r], masks[r:]

def windows(prefix, block, k):
    # Mark sheet 0 explicitly so its two replacement edges cannot be
    # mistaken for an ordinary spoke. Max shift magnitude is three.
    word = [(i == 0, p) for i, p in enumerate(prefix+block*k)]
    return {tuple(word[(i+j) % len(word)] for j in range(4))
            for i in range(len(word))}

for e in ((0,1,1,-1,-1), (0,1,2,0,3)):
    print("shifts:", e)
    for D in (1, -1):
        for r in range(1, 16, 2):
            sol = template(e, r, D)
            if sol is None:
                continue
            prefix, block = sol
            assert sum(2*m.bit_count()-5 for pair in block for m in pair) == 0
            assert windows(prefix, block, 3) == windows(prefix, block, 4)
            assert all(verify(e, prefix+block*k) == (D, 1) for k in (3, 4, 5, 25))
            small = [(r+2*k, verify(e, prefix+block*k)) for k in (0,1,2) if r+2*k >= 3]
            print(" D", D, "prefix", prefix, "repeat", block,
                  "certified all odd n >=", r+6, "; shorter (n,(D,maxdeg)):", small)
            break
        else:
            print(" D", D, "no two-sheet tail found through prefix length 15")
```
