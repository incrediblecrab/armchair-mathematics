```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import Counter
import networkx as nx

def tails(t, h):
    # A[i] = L(t+2i,i); c = binom(t+2i,i).
    A, c = [1], 1
    for i in range(h):
        m = t + 2*i
        A.append(4*A[-1] + (t-1)*c//(i+1))
        c = c*(m+1)*(m+2)//((i+1)*(m+1-i))
    return A

def benchmark(n, p, q):
    h, e = divmod(n-p-q, 2)
    U, V = tails(p, h), tails(q, h)
    scores = [(U[i]*V[h-i]) << e for i in range(h+1)]
    B = max(scores)
    return B, [i for i, v in enumerate(scores) if v == B]

def minima(u, v, sizes):
    I = sum(max(0, l+k-m) for (l,_),(k,_),m in zip(u,v,sizes))
    O = sum(max(0, m-h-j) for (_,h),(_,j),m in zip(u,v,sizes))
    return I, O

def exchange(sizes, bins, p, q, membership, expected):
    n = sum(sizes)
    B, splits = benchmark(n,p,q)
    groups = []
    for m, intervals in zip(sizes,bins):
        groups.append([(lo,hi,sum(comb(m,k) for k in range(lo,hi+1)))
                       for lo,hi in intervals])
    weights, P, Q = {}, set(), set()
    for b in product(*groups):
        u = tuple((lo,hi) for lo,hi,_ in b)
        # Membership must be constant within each pooled cell.
        flags = {membership(x) for x in product(*(sorted(set(z)) for z in u))}
        assert len(flags) == 1
        a,bq = flags.pop()
        if a or bq:
            weights[u] = prod(w for _,_,w in b)
            if a: P.add(u)
            if bq: Q.add(u)
    def mass(f):
        return sum(weights[u] for u in f)
    assert (mass(P),mass(Q)) == expected
    D, R = sorted(Q-P), sorted(P-Q)
    G = nx.DiGraph()
    source, sink = "source", "sink"
    G.add_nodes_from((source,sink))
    for u in D: G.add_edge(source,u,capacity=weights[u])
    for v in R: G.add_edge(v,sink,capacity=weights[v])
    edges = 0
    for u,v in product(D,R):
        i,o = minima(u,v,sizes)
        if i < p or o < q:
            G.add_edge(u,v,capacity=(1 << n)+1)
            edges += 1
    residual = nx.algorithms.flow.preflow_push(G,source,sink)
    cut = residual.graph["flow_value"]
    # Recover the smallest source side of a minimum cut.
    seen, stack = {source}, [source]
    while stack:
        x = stack.pop()
        for y,e in residual[x].items():
            if y not in seen and e["flow"] < e["capacity"]:
                seen.add(y)
                stack.append(y)
    assert sink not in seen
    assert cut == sum(e["capacity"] for x,y,e in G.edges(data=True)
                      if x in seen and y not in seen)
    for x in G:
        net = sum(e["flow"] for e in residual[x].values())
        assert net == (cut if x == source else -cut if x == sink else 0)
    assert all(0 <= residual[x][y]["flow"] <= e["capacity"]
               for x,y,e in G.edges(data=True))
    donor = (Q-P) & seen
    kept = (P & Q) | donor | ((P-Q)-seen)
    opt = mass(kept)
    assert opt == mass(P|Q)-cut
    pairs = [minima(u,v,sizes) for u,v in combinations_with_replacement(kept,2)]
    mi, mo = min(i for i,o in pairs), min(o for i,o in pairs)
    assert mi >= p and mo >= q
    out = dict(n=n,P=mass(P),Q=mass(Q),common=mass(P&Q),union=mass(P|Q),
               cut=cut,opt=opt,B=B,splits=splits,delta=opt-B,
               profiles=(len(D),len(R)),edges=edges,minima=(mi,mo),
               donor_count=len(donor))
    if opt > B:
        out.update(sizes=sizes,donor=sorted(donor),removed=sorted((P-Q)&seen))
    return out

bit = [(0,0),(1,1)]
def nested(p,q,r,s,d=1):
    m,k = p+2*r,q+2*s
    sizes = [m,1,2*d-1,1,k]
    xmin,xpool = max(0,p+r-d),p+r+d
    ymax,ypool = min(k,s+d),s-d
    xs = [(x,x) for x in range(xmin,min(m+1,xpool))]
    if xpool <= m: xs.append((xpool,m))
    ys = ([(0,ypool)] if ypool >= 0 else [])
    ys += [(y,y) for y in range(max(0,ypool+1),ymax+1)]
    bins = [xs,bit,[(j,j) for j in range(2*d)],bit,ys]
    def membership(u):
        x,a,j,b,y = u
        return (m-x <= r and j+b+y <= s+d,
                m+2*d-x-a-j <= r+d and y <= s)
    U,V = tails(p,r+d),tails(q,s+d)
    return exchange(sizes,bins,p,q,membership,
                    (2*U[r]*V[s+d],2*U[r+d]*V[s]))

ts = list(range(1,129)) + [160,192,256,512]
outcomes = Counter()
for t in ts:
    z = nested(t,t,t,t)
    sign = (z["delta"] > 0) - (z["delta"] < 0)
    outcomes[sign] += 1
    if t in (1,2,3,4,5) or sign > 0:
        print("symmetric",t,z,flush=True)
    if sign > 0:
        break
print("symmetric signs (opt-B):",dict(outcomes), "last t:",t,flush=True)

p,q,r,n = 2,162,100,365
m = n-5
def five(u):
    a,b,c,d,e,y = u
    return (a+b == 2 and y+d+e <= r,
            a+c+d+e >= 3 and y <= r-1)
# At y<=98, even y'=100 leaves >=162 tail zeros; the tail
# contributes no forced common ones at any allowed pair of occupancies.
z = exchange([1]*5+[m],[bit]*5+[[(0,98),(99,99),(100,100)]],
             p,q,five,(2*tails(q,r)[r],10*tails(q,r-1)[r-1]))
print("five-point splice",z,flush=True)
```
