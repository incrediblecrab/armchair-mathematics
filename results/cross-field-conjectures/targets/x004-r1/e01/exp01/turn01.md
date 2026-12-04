```python
from collections import Counter
from itertools import combinations, permutations, product
import sys

sys.setrecursionlimit(30000)

# Rows encode a.p >= b, where p is the vector of four descending utility gaps.
forms = ((1,0,-1,0), (1,0,-1,-1), (1,0,0,-1), (1,1,0,-1), (0,1,0,-1))

def feasible(signs):
    rows = {tuple(int(i == j) for j in range(4)) + (1,) for i in range(4)}
    for a, s in zip(forms, signs):
        for direction in ((s,) if s else (1, -1)):
            rows.add(tuple(direction * c for c in a) + (int(s != 0),))
    # Exact Fourier-Motzkin elimination; positive gaps and strict comparisons
    # can simultaneously have margin >= 1 by common positive scaling.
    for k in (1, 2, 0, 3):
        pos = [a for a in rows if a[k] > 0]
        neg = [a for a in rows if a[k] < 0]
        rows = {a for a in rows if a[k] == 0}
        for a in pos:
            for b in neg:
                rows.add(tuple((-b[k])*x + a[k]*y for x, y in zip(a, b)))
        if any(not any(a[:4]) and a[4] > 0 for a in rows):
            return False
    return True

def sign(x):
    return (x > 0) - (x < 0)

def utility_types():
    feasible_signs = {s for s in product((-1,0,1), repeat=5) if feasible(s)}
    representatives = {}
    for p, q, r in product((2,4,6), range(1,8), range(1,8)):
        u = (p+q+r+4, q+r+4, r+4, 4, 0)
        s = tuple(sign(u[a]+u[d]-u[b]-u[c])
                  for a,b,c,d in combinations(range(5), 4))
        representatives.setdefault(s, u)
    assert set(representatives) == feasible_signs
    print("Feasible types by number of equality signs:",
          sorted(Counter(s.count(0) for s in feasible_signs).items()))
    return list(representatives.values())

P = list(permutations(range(5)))
I = {r: i for i, r in enumerate(P)}
K = len(P)

def swap(r, j):
    return r[:j] + (r[j+1], r[j]) + r[j+2:]

def rr(a, b):
    left = set(range(5))
    bundles = ([], [])
    for t, ranking in enumerate((a,b,a,b,a)):
        g = next(g for g in ranking if g in left)
        left.remove(g)
        bundles[t % 2].append(g)
    return bundles

adj = [tuple(I[swap(r,j)] for j in range(4)) for r in P]
neighbors = []
pair = []
for i, a in enumerate(P):
    for j, b in enumerate(P):
        neighbors.append((tuple(h*K+j for h in adj[i]), tuple(i*K+h for h in adj[j])))
        second = rr(a,b)[1]
        assert len(set(second)) == 2
        pair.append(sum(1 << g for g in second))

def payoff_table(u, mover):
    # Indexed by agent 2's pair mask; agent 1 gets its complement.
    return tuple(sum(u[g] for g in range(5) if ((mask >> g) & 1) == mover)
                 for mask in range(32))

class Cycle(Exception):
    pass

def search(root, pay):
    height, active, stack, edges = {}, set(), [], []
    tied = distinct_tied = False

    def visit(x):
        nonlocal tied, distinct_tied
        if x in active:
            raise Cycle(stack + [x])
        if x in height:
            return height[x]
        stack.append(x)
        active.add(x)
        h = 0
        for i, ns in enumerate(neighbors[x]):
            table = pay[i]
            scores = tuple(table[pair[y]] for y in ns)
            best = max(scores)
            if best <= table[pair[x]]:
                continue
            opts = [y for y,v in zip(ns,scores) if v == best]
            if len(opts) > 1:
                tied = True
                distinct_tied |= len({pair[y] for y in opts}) > 1
            for y in opts:
                edges.append((x,y))
                h = max(h, 1 + visit(y))
        stack.pop()
        active.remove(x)
        height[x] = h
        return h

    h = visit(root)
    return h, len(height), frozenset(edges), tied, distinct_tied

def rankings(x):
    i,j = divmod(x,K)
    return P[i],P[j]

def display(r):
    return ''.join(str(g+1) for g in r)

def certificate(walk, u):
    print("Truth:", tuple(map(display, rankings(walk[0]))),
          "utilities in item order 12345:", u)
    print("Repeated profile at iterations", walk.index(walk[-1]), "and", len(walk)-1)
    for t,(x,y) in enumerate(zip(walk,walk[1:])):
        old,new = rankings(x),rankings(y)
        (i,) = [i for i in (0,1) if old[i] != new[i]]
        choices = [old[i]] + [swap(old[i],j) for j in range(4)]
        chosen = choices.index(new[i])
        scores = []
        for r in choices:
            bids = list(old)
            bids[i] = r
            scores.append(sum(u[i][g] for g in rr(*bids)[i]))
        assert chosen and scores[chosen] == max(scores) and scores[chosen] > scores[0]
        print(t, tuple(map(display,old)), "mover", i+1, "swap positions",
              (chosen,chosen+1), "payoffs [stay,12,23,34,45]", scores)
    print(len(walk)-1, tuple(map(display,rankings(walk[-1]))))

def main():
    types = utility_types()
    first = [(u,payoff_table(u,0)) for u in types]
    lengths = Counter()
    cases = states = edge_count = ties = distinct_ties = varying = 0
    for root, truth2 in enumerate(P):  # Profile ID 0*K + root: first report is 12345.
        graphs = set()
        second = []
        for v in types:
            u = tuple(v[truth2.index(g)] for g in range(5))
            second.append((u,payoff_table(u,1)))
        for u1, t1 in first:
            for u2, t2 in second:
                cases += 1
                try:
                    h,n,e,t,d = search(root,(t1,t2))
                except Cycle as exc:
                    print("CYCLE, starting case", cases)
                    certificate(exc.args[0], (u1,u2))
                    return
                lengths[h] += 1
                states += n
                edge_count += len(e)
                ties += t
                distinct_ties += d
                graphs.add(e)
        varying += len(graphs) > 1
    assert cases == 120 * 39**2
    print("Completed cases:", cases, "reachable cycles: 0")
    print("Reachable profiles and directed edges, summed over cases:", states, edge_count)
    print("Longest execution length -> number of starting cases:", sorted(lengths.items()))
    print("Cases with reachable ties between profitable best reports:", ties,
          "including ties between distinct bundles:", distinct_ties)
    print("Relative truthful rankings whose reachable edge set depends on utility type:", varying)

main()
```
