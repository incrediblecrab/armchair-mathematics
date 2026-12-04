```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx

def hall(k, slope, offset, T):
    n, h = 5*k, 2*k
    w = [max(0, slope*x-offset) for x in range(h)] + [T]
    def f(d):
        return w[abs(d-h)]

    # A=S∩T', B=S\T', C=T'\S, U=V\(S∪T'), with S not sending to T'.
    # Shrink the Hall witness to |S|+|T'|=n+1, so |U|=|A|-1.
    # A is nonempty and lies in one class, which we distinguish as class 0.
    forced = {(0,1), (2,0), (2,1)}  # A->B, C->A, C->B
    def exact_flow(rows):
        color, group = [], []
        for i,row in enumerate(rows):
            for g,count in enumerate(row):
                color.extend([i]*count)
                group.extend([g]*count)
        fixed = [0]*n
        free_inc = [0]*n
        free, arcs = [], []
        all_edges = [(x,y) for x,y in combinations(range(n),2) if color[x]!=color[y]]
        for x,y in all_edges:
            if (group[x],group[y]) in forced:
                arcs.append((x,y)); fixed[x] += 1
            elif (group[y],group[x]) in forced:
                arcs.append((y,x)); fixed[y] += 1
            else:
                free.append((x,y)); free_inc[x] += 1; free_inc[y] += 1
        G = nx.MultiDiGraph()
        G.add_nodes_from(range(n), demand=0)
        G.add_node(n, demand=len(free))
        for j,(x,y) in enumerate(free,n+1):
            G.add_node(j,demand=-1)
            for v in (x,y):
                G.add_edge(j,v,capacity=1,weight=0)
        for v,(lo,m) in enumerate(zip(fixed,free_inc)):
            marg = Counter(f(d+1)-f(d) for d in range(lo,lo+m))
            for cost,cap in marg.items():
                G.add_edge(v,n,capacity=cap,weight=cost)
        cost, flow = nx.network_simplex(G)
        for j,(x,y) in enumerate(free,n+1):
            arcs.append((x,y) if sum(flow[j][x].values()) else (y,x))
        E = set(arcs)
        deg = Counter(x for x,y in arcs)
        value = sum(f(deg[v]) for v in range(n))
        assert value == cost+sum(map(f,fixed))
        assert len(E)==10*k*k and all(((x,y) in E)^((y,x) in E) for x,y in all_edges)
        assert not any(group[x] in (0,1) and group[y] in (0,2) for x,y in E)
        assert sum(g in (0,1) for g in group)+sum(g in (0,2) for g in group)==n+1
        bits = ''.join('1' if (x,y) in E else '0' for x,y in all_edges)
        return value,bits

    # Integer Jensen bound for a group whose total outdegree (or indegree)
    # is at most upper. Its signed deficit is at least m*h-upper.
    def lower(m, upper):
        if not m or upper >= m*h:
            return 0
        q,t = divmod(m*h-upper,m)
        return (m-t)*w[q] + (t*w[q+1] if t else 0)

    counts, solved, best = Counter(), Counter(), {}
    for a in range(1,k+1):
        for u0 in range(min(k-a,a-1)+1):
            rest = a-1-u0
            for us in combinations_with_replacement(range(rest+1),4):
                if sum(us)!=rest:
                    continue
                u = (u0,)+us
                cap = (k-a-u0,)+tuple(k-z for z in us)
                for b in product(*(range(v+1) for v in cap)):
                    if any(u[i]==u[i+1] and b[i]>b[i+1] for i in (1,2,3)):
                        continue
                    B = sum(b)
                    C = n-2*a+1-B
                    if B>C:
                        continue
                    c = tuple(x-y for x,y in zip(cap,b))
                    if B==C and (b[0],tuple(zip(us,b[1:]))) > (c[0],tuple(sorted(zip(us,c[1:])))):
                        continue
                    counts[a] += 1
                    # Each A-vertex has forced outdegree B-b[0], and only
                    # outside-class U-edges can raise it.
                    lo = B-b[0]
                    hi = lo+a-1-u0
                    L = a*w[max(0,lo-h,h-hi)]
                    if L>T:
                        continue
                    # B can send only internally and to U; C can receive
                    # only internally and from U. Internal edges count once.
                    for sizes,m in ((b,B),(c,C)):
                        internal = (m*m-sum(x*x for x in sizes))//2
                        to_U = m*(a-1)-sum(x*y for x,y in zip(sizes,u))
                        L += lower(m,internal+to_U)
                    if L>T:
                        continue
                    rows = tuple((a if i==0 else 0,b[i],c[i],u[i]) for i in range(5))
                    val,bits = exact_flow(rows)
                    assert val>=L
                    solved[a] += 1
                    best[a] = min(best.get(a,val),val)
                    if val<T:
                        print("LOCAL HALL COUNTEREXAMPLE:",k,val,"class rows (A,B,C,U):",rows,
                              "cross-class bits, lex x<y, 1 means x->y:",bits,flush=True)
                        return
    print("k",k,"Hall templates by |A|",dict(counts),
          "flow calls on all unpruned templates",dict(solved),
          "min flow cost among unpruned by |A|",best,flush=True)
    assert min(best.values())==T

for args in ((6,5,13,56),(7,1,3,12),(8,2,7,27)):
    hall(*args)
```
