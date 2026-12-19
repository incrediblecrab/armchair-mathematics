```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import networkx as nx

def check_all_colorings(a, b):
    cycles = [list(range(a)), list(range(a, a+b))]
    E = [(u, c[(k+1) % len(c)]) for c in cycles for k,u in enumerate(c)]
    R = [u for c in cycles for k,u in enumerate(c) if k % 2 == 0]
    n = len(R)
    ports = range(a+b)
    cycle_edges = {tuple(sorted(e)) for e in E}

    def distances(edges):
        L = nx.line_graph(nx.Graph(edges))
        names = {tuple(sorted(e)): e for e in L}
        D = dict(nx.all_pairs_shortest_path_length(L))
        le = [names[tuple(sorted(e))] for e in edges]
        return lambda i,j: D[le[i]].get(le[j], float("inf"))

    d = distances(E)
    back = [[j for j in range(i) if d(R[i],R[j]) <= 2] for i in range(n)]
    words = []
    def generate(w, largest):
        if len(w) == n:
            words.append(tuple(w))
            return
        for k in range(min(4, largest+2)):
            if all(w[j] != k for j in back[len(w)]):
                generate(w+[k], max(k, largest))
    generate([], -1)  # First-occurrence labels quotient only global color permutations.
    all_words = (1 << len(words))-1
    incident = [[i for i,e in enumerate(R) if u in E[e]] for u in ports]
    allow = [[all_words for _ in ports] for _ in ports]
    for u,v in combinations(ports, 2):
        if (u,v) not in cycle_edges:
            pairs = [(i,j) for i in incident[u] for j in incident[v]]
            allow[u][v] = allow[v][u] = sum(
                1 << k for k,w in enumerate(words) if all(w[i] != w[j] for i,j in pairs))

    @lru_cache(None)
    def branches(rem):
        ubit = rem & -rem
        u = ubit.bit_length()-1
        tail = rem ^ ubit
        choices = []
        bits = tail
        while bits:
            vbit = bits & -bits
            v = vbit.bit_length()-1
            choices.append(((u,v), tail ^ vbit, allow[u][v]))
            bits ^= vbit
        return choices

    hist = Counter()
    best = len(words)+1
    witness = None
    stack = []
    def visit(rem, live):
        nonlocal best, witness
        if not rem:
            count = live.bit_count()
            hist[count] += 1
            if count < best:
                best = count
                witness = ([e for e in stack if tuple(sorted(e)) not in cycle_edges], live)
            return
        for e, rest, compatible in branches(rem):
            stack.append(e)
            visit(rest, live & compatible)
            stack.pop()

    # Rotate defects to 0,a. Reflect each cycle independently about its
    # defect to put its other marked port in the first half.
    cases = 0
    for i in range(1, a//2+1):
        for j in range(a+1, a+b//2+1):
            stack[:] = [(0,j), (i,a)]
            taken = sum(1 << u for e in stack for u in e)
            visit(((1 << (a+b))-1) ^ taken, allow[0][j] & allow[i][a])
            cases += 1

    # Every partial matching extends to a pairing of its free ports in the
    # complete graph. Erase any fictitious cycle-edge pairs afterwards;
    # the result still contains the original matching. Thus testing these
    # completions suffices, without assuming that partial matchings in the
    # permitted graph can always be extended to perfect matchings there.
    assert sum(hist.values()) == cases * 135135  # 13!! on 14 free ports
    M, live = witness
    d = distances(E + M)
    conflict = [(i,j) for i,j in combinations(range(n),2) if d(R[i],R[j]) <= 2]
    direct = sum(1 << k for k,w in enumerate(words) if all(w[i]!=w[j] for i,j in conflict))
    assert direct == live
    print((a,b), "base words",len(words),"marked placements",cases,
          "pairings",sum(hist.values()),"uncolorable",hist[0],
          "min inequivalent words",best,"attaining pairings",hist[best],flush=True)
    print("minimum witness M",M,"2|E(H)|",2*len(conflict),flush=True)
    if live:
        w = words[(live & -live).bit_length()-1]
        colors = [1]*len(E) + [0]*len(M)
        for i,k in zip(R,w):
            colors[i] = 2+k
        minima = tuple(min((d(i,j) for i,j in combinations(range(len(colors)),2)
                            if colors[i] == colors[j] == k), default=float("inf"))
                       for k in range(6))
        assert all(v >= 2+(k>=2) for k,v in enumerate(minima))
        print("cycle word, M=0", ''.join(map(str, colors[:len(E)])),
              "minimum line distances",minima,flush=True)
    branches.cache_clear()

for a in (3,5,7,9):
    check_all_colorings(a,18-a)
```
