```python
from collections import Counter
from fractions import Fraction as F
from math import isqrt
import networkx as nx

A, T, lam = 6, 1000, 520  # weight 13/25 on the component bound, 12/25 on Delta

# When can the BFS term actually exceed the star term in a component?
# If max direct degree is g, this requires sum h >= 12(g-2)+1,
# where h=min(6,(a-5)_+). Each positive h costs at least h+3 core excess.
def excess_needed(g):
    hmax = min(A, g - 5)
    need = (A + 6) * (g - 2) + 1
    return need + 3 * ((need + hmax - 1) // hmax)

# g>=20 already needs at least 217 units just in sum h.
threshold, best_g = min((excess_needed(g), g) for g in range(6, 21))
print("necessary core excess for BFS to improve star:", threshold, "at g =", best_g)
print("below this threshold the componentwise maximum is exactly the star bound")

def screen(k):
    L = 2*k - 2
    assert L < threshold
    Q = 6*L
    u = [0] + [isqrt(T*T//d) for d in range(1, L+4)]
    y = [max(0, u[2]-v-1) for v in u]
    p = {3: 13}
    for d in range(4, L+4):
        p[d] = min(2*y[3]*y[d]//T-13, (2*y[4]*y[d]-y[4]**2)//T)
    assert all(T*(p[i]+p[j]) <= 2*y[i]*y[j]
               for i in p for j in range(i, L+4))

    by_d = [[] for _ in u]
    for c in range(2, L+3):
        for b in (0, 1):
            if (c,b) == (2,0):
                continue
            d = c+b
            B = (c*(u[2]+1-u[d])**2 + b*(T-u[d])**2 + T-1)//T
            for a in range(c+1):
                W = Q*a//(a+1) if a < 3 else Q + 6*(a-3)*(c-2)
                v = Q*(B-a*p[d]-lam*b) + (lam//2)*Q*a - lam*W
                by_d[d].append((c-2, a%2, v, (c,b,a)))

    # Exact unbounded knapsack for the additive star certificate from the log:
    # sum(c-2)=L, even sum(a), d<=D. No fractional vertex multiplicities.
    # c=2 marks have negative score, so at most one parity repair is needed.
    opts = {}
    winner = None
    local = None
    for D in range(3, L+4):
        target = Q*((T-lam)*D + lam*k)
        for x, bit, v, state in by_d[D]:
            key = (x, bit)
            if key not in opts or v > opts[key][0]:
                opts[key] = (v, state)
            if x:
                z = F(L*v, x) - target
                if local is None or z > local[0]:
                    local = (z, state)
        assert all(v < 0 for (x,_),(v,_) in opts.items() if not x)
        choices = [(x,bit,v,state) for (x,bit),(v,state) in opts.items() if x]
        # Bound cheaply before solving at this D.
        if winner is not None and all(L*v <= x*(target+winner[0])
                                      for x,_,v,_ in choices):
            continue
        neg = -10**40
        val = [[neg, neg] for _ in range(L+1)]
        prev = [[None, None] for _ in range(L+1)]
        val[0] = [0, opts[(0,1)][0]]
        for j in range(1, L+1):
            for x,bit,v,state in choices:
                if x > j:
                    continue
                for parity in (0,1):
                    old = val[j-x][parity^bit]
                    if old != neg and old+v > val[j][parity]:
                        val[j][parity] = old+v
                        prev[j][parity] = (x,bit,state)
        score = val[L][0]-target
        if winner is None or score > winner[0]:
            j, parity, counts = L, 0, Counter()
            while j:
                x,bit,state = prev[j][parity]
                counts[state] += 1
                j, parity = j-x, parity^bit
            if parity:
                counts[opts[(0,1)][1]] += 1
            winner = (score, D, counts)
    score, D, counts = winner
    assert max(c+b for c,b,a in counts) == D
    return F(local[0], Q*T), local[1], F(score, Q*T), D, counts

for k in range(53, 1 + (threshold-1)//2 + 1):
    local, state, upper, D, counts = screen(k)
    print(f"k={k}: local S-H <= {local} at {state}; integer-profile S-H <= {upper}; Delta={D}")
    if upper > 0:
        print("first survivor of additive relaxation (c,b,a):", sorted(counts.items()))
        vertices = [s for s,n in sorted(counts.items()) for _ in range(n)]
        deg = [a for c,b,a in vertices]
        graphical = nx.is_graphical(deg, method="eg")
        print("simple direct degree sequence realizable:", graphical)
        if not graphical:
            ds = sorted(deg, reverse=True)
            print("positive-support size:", sum(x>0 for x in ds), "max direct degree:", ds[0])
            for j in range(1,len(ds)+1):
                lhs, rhs = sum(ds[:j]), j*(j-1)+sum(min(j,a) for a in ds[j:])
                if lhs > rhs:
                    print("Erdos-Gallai obstruction: j, lhs, rhs =", j, lhs, rhs)
                    break
        else:
            G = nx.havel_hakimi_graph(deg)
            assert [G.degree(v) for v in range(len(deg))] == deg
            pair = Counter(tuple(sorted((sum(vertices[v][:2]),sum(vertices[w][:2]))))
                           for v,w in G.edges())
            comp = []
            for C in nx.connected_components(G):
                star = max(0,max(deg[v] for v in C)-2)
                bfs = F(sum(min(A,max(0,deg[v]-5)) for v in C), A+6)
                comp.append((len(C),star,bfs))
            print("one realization's endpoint-degree pairs:", sorted(pair.items()))
            print("its components (size, star, BFS):", comp)
        break
```
