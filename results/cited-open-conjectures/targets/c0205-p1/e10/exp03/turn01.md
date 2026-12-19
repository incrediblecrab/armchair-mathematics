```python
from itertools import combinations
import networkx as nx

def certify(n, E):
    full = (1 << n) - 1
    out, inc = [0]*n, [0]*n
    for u, v in E:
        out[u] |= 1 << v
        inc[v] |= 1 << u
    live = [full ^ sum(1 << v for v in S)
            for k in range(3) for S in combinations(range(n), k)]

    def reach(adj, start, allowed):
        seen = todo = 1 << start
        while todo:
            b = todo & -todo
            new = adj[b.bit_length()-1] & allowed & ~seen
            todo = (todo ^ b) | new
            seen |= new
        return seen

    for L in live:
        r = (L & -L).bit_length()-1
        assert reach(out, r, L) == reach(inc, r, L) == L

    witnesses, removable = {}, []
    for u, v in sorted(E):
        out[u] ^= 1 << v
        ends = (1 << u) | (1 << v)
        for L in live:
            if L & ends != ends:
                continue
            X = reach(out, u, L)
            if not (X >> v) & 1:
                Y = L ^ X
                assert [(a,b) for a,b in E if X >> a & 1 and Y >> b & 1] == [(u,v)]
                witnesses[u,v] = (X, full ^ L, Y)
                break
        else:
            removable.append((u,v))
        out[u] ^= 1 << v
    return removable, witnesses, len(live), out

def optimize(role, cap):
    n = len(role)
    fixed = {(n-3+i, j) for i in range(3) for j in range(i+1)}
    for t in (0, n-3):
        fixed.update(combinations(range(t,t+3), 2))
    choices = [(u,v) for u in range(n) for v in range(u+1,min(n,u+cap+1))
               if (u,v) not in fixed]
    dout = [3 + (c == "P") for c in role]
    din = [3 + (c == "Q") for c in role]
    supply, demand = dout[:], din[:]
    for u,v in fixed:
        supply[u] -= 1
        demand[v] -= 1
    assert min(supply+demand) >= 0 and sum(supply) == sum(demand)

    def heavy(u,v):
        return int(role[u] == "P" and role[v] == "Q")

    G = nx.DiGraph()
    for i in range(n):
        G.add_node(i, demand=-supply[i])
        G.add_node(n+i, demand=demand[i])
    for u,v in choices:
        G.add_edge(u,n+v, capacity=1, weight=heavy(u,v))
    try:
        optimum, flow = nx.network_simplex(G)
    except nx.NetworkXUnfeasible:
        source, sink = 2*n, 2*n+1
        for i in range(n):
            G.add_edge(source,i,capacity=supply[i])
            G.add_edge(n+i,sink,capacity=demand[i])
        cut, (L,R) = nx.minimum_cut(G,source,sink)
        assert cut == sum(d["capacity"] for u,v,d in G.edges(data=True)
                          if u in L and v in R) < sum(supply)
        return None

    E = fixed | {(u,v) for u,v in choices if flow[u][n+v]}
    assert all(sum(a==i for a,b in E)==dout[i] and
               sum(b==i for a,b in E)==din[i] for i in range(n))
    H = {(u,v) for u,v in E if heavy(u,v)}
    assert len(H) == optimum == n//2 + sum(role[u]=="Q" and role[v]=="P" for u,v in E)

    # Exact optimality certificate: nonnegative reduced cost on every
    # residual arc. Any other degree completion differs by a circulation.
    residual = [(n+v,u,-heavy(u,v)) if (u,v) in E else (u,n+v,heavy(u,v))
                for u,v in choices]
    p = [0]*(2*n)
    for _ in range(2*n):
        for a,b,c in residual:
            p[b] = min(p[b],p[a]+c)
    assert all(c+p[a]-p[b] >= 0 for a,b,c in residual)

    removable,witnesses,checks,masks = certify(n,E)
    assert set(removable) == H, (role, removable, H)
    if not removable:
        print("HIT", role, sorted(E), list(zip(din,dout)), checks, witnesses, flush=True)
    return optimum, len(E), checks, masks, sorted(H)

print("Entries: base, then swap middle positions i,i+1 for i=1,2,...; '-' = infeasible.")
for n in (18,20):
    for cap in (6,n-1):
        for pair in ("PQ","QP"):
            base = pair*((n-6)//2)
            line = []
            for i in (range(len(base)) if cap==6 else [0]):
                mid = base if i==0 else base[:i-1]+base[i]+base[i-1]+base[i+1:]
                ans = optimize("PPP"+mid+"QQQ",cap)
                line.append("-" if ans is None else str(ans[0]))
                if ans is not None and cap==n-1:
                    h,m,t,masks,H = ans
                    print("Uncapped minimizer:", n, mid, "arcs", m, "critical", m-h,
                          "removable", h, "base deletion checks", t,
                          "outgoing masks (bit j = head j)", masks,
                          "removable arcs", H, flush=True)
            print(n, "cap",cap, "middle starts",pair, ":", " ".join(line), flush=True)
```
