```python
from itertools import combinations
from time import monotonic

N, W = 256, 161
FULL = (1 << N) - 1
V = list(range(1, 128, 2))
bad_pairs = [(1, r) for r in (3, 25, 37, 43, 87)]
bad_triples = [(1, 11, 15), (1, 5, 9), (1, 5, 27), (1, 15, 19)]

def unsigned(t):
    t %= N
    return min(t, N-t)

def rotate(b, s):
    return ((b >> s) | (b << (N-s))) & FULL

# Independent of SAT: rotate an exact-weight mask after a minimum of its
# prefix discrepancy. Then every prefix of length i has >= ceil(161*i/256)
# selections, and the final position is omitted.
need = [(W*i+255)//256 for i in range(257)]

def prefix_search(steps, limit=500000):
    links = [[] for _ in range(N)]
    for j in range(N):
        by_neighbor = {}
        for s in steps:
            for a, b in ((j-s, j+s), (j+s, j+2*s), (j-2*s, j-s)):
                a, b = a % N, b % N
                for x, y in ((a, b), (b, a)):
                    if x < j:
                        by_neighbor[x] = by_neighbor.get(x, 0) | (1 << y)
        links[j] = [(1 << x, m) for x, m in by_neighbor.items()]
    nodes, depth = 0, 0
    class Budget(Exception):
        pass
    def dfs(j, count, selected, blocked):
        nonlocal nodes, depth
        nodes += 1
        depth = max(j, depth)
        if nodes > limit:
            raise Budget
        if count < need[j] or blocked.bit_count() > N-W:
            return False
        # The 256 progressions in each direction contain exactly 3W
        # selections in total. Two known omissions in a progression cost
        # at least one unit of the deficit 2N-3W; three cost two.
        for s in steps:
            b1, b2 = rotate(blocked, s), rotate(blocked, 2*s)
            double = blocked & b1
            if ((double | ((blocked | b1) & b2)).bit_count()
                    + (double & b2).bit_count() > 2*N-3*W):
                return False
        if j == N:
            return True
        bit = 1 << j
        if not blocked & bit:
            more = blocked
            for other, ban in links[j]:
                if selected & other:
                    more |= ban
            if dfs(j+1, count+1, selected | bit, more):
                return True
        return dfs(j+1, count, selected, blocked | bit)
    try:
        answer = dfs(0, 0, 0, 1 << 255)
    except Budget:
        answer = None
    return answer, nodes, depth

for S in bad_pairs + bad_triples:
    t = monotonic()
    res, nodes, depth = prefix_search(S)
    print("prefix DFS", S, res, "nodes", nodes, "depth", depth,
          "seconds", round(monotonic()-t, 2), flush=True)
    assert res is not True

# Independently maximize the size allowed by the pair and triple obstructions.
# Once vertex v is chosen, each forbidden triple (v,a,b) deletes edge (a,b).
def orbit(C):
    return {tuple(sorted(unsigned(u*t)//2 for t in C)) for u in V}

def clique_certificate(use_triples):
    allv = (1 << 64)-1
    adj = [allv ^ (1 << i) for i in range(64)]
    for S in bad_pairs:
        for i, j in orbit(S):
            adj[i] &= ~(1 << j)
            adj[j] &= ~(1 << i)
    bans = [[0]*64 for _ in range(64)]
    if use_triples:
        for S in bad_triples:
            for C in orbit(S):
                for v in C:
                    i, j = (a for a in C if a != v)
                    bans[v][i] |= 1 << j
                    bans[v][j] |= 1 << i
    def updated(A, v):
        return [a & ~b for a, b in zip(A, bans[v])] if use_triples else A
    best, nodes = (0,), 0
    def visit(C, P, A):
        nonlocal best, nodes
        nodes += 1
        if len(C) > len(best):
            best = C
        # Greedy proper coloring bounds every clique in each initial
        # segment of 'order' by the color number at that position.
        left, color, order = P, 0, []
        while left:
            color += 1
            avail = left
            while avail:
                bit = avail & -avail
                i = bit.bit_length()-1
                left ^= bit
                avail &= ~(A[i] | bit)
                order.append((bit, i, color))
        for bit, i, ub in reversed(order):
            if len(C)+ub <= len(best):
                return
            visit(C+(i,), P & A[i], updated(A, i))
            P ^= bit
    visit((0,), adj[0], updated(adj, 0))
    return sum(a.bit_count() for a in adj)//2, nodes, sorted(2*i+1 for i in best)

for with_triples in (False, True):
    edges, nodes, C = clique_certificate(with_triples)
    print("triple cuts", with_triples, "pair edges", edges, "maximum", len(C),
          "normalized search nodes", nodes, "witness for these cuts only", C,
          flush=True)
```
