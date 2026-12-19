```python
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import comb, isqrt
import networkx as nx
import sympy as sp

J = 5
Q = 10**9
lo = {d: isqrt(Q*Q // d) for d in range(1, 9)}
hi = {d: lo[d] + (d*lo[d]**2 != Q*Q) for d in lo}

def kernels(k):
    for v in range(1, 2*k-1):
        pairs = list(combinations_with_replacement(range(v), 2))
        seen = set()
        for E in combinations_with_replacement(pairs, v+k-1):
            if E in seen:
                continue
            deg = Counter(x for edge in E for x in edge)
            if any(deg[x] < 3 for x in range(v)):
                continue
            G = nx.Graph()
            G.add_nodes_from(range(v))
            G.add_edges_from(E)
            if not nx.is_connected(G):
                continue
            for p in permutations(range(v)):
                seen.add(tuple(sorted(tuple(sorted((p[x], p[y]))) for x,y in E)))
            yield tuple(deg[x] for x in range(v)), E

def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(J+1)]

def power(a,p):
    z = [1]+[0]*J
    for _ in range(p):
        z = mul(z,a)
    return z

def placements(E):
    # Coefficient j counts corridor lengths and positions of j ordered marks,
    # before choosing their tail heights. Kernel corridors are distinguished.
    z = [1]+[0]*J
    for (u,v),p in Counter(E).items():
        if u == v:
            # No mark: loop lengths 3,4. One mark: two parallel segments,
            # either may be direct but not both. More marks: no collision.
            g = power([2,8]+[3**(i+1) for i in range(2,J+1)],p)
        else:
            # Zero or one unmarked direct corridor per parallel class.
            a = [2]+[3**(i+1) for i in range(1,J+1)]
            g = [x+p*y for x,y in zip(power(a,p),power(a,p-1))]
        z = mul(z,g)
    return z

def add(c,a,b,n=1):
    if n and a != b:
        c[tuple(sorted((a,b)))] += n

def vertex_budget(c,d,h,n=1):
    D = d + int(h != 0)
    # Each core corridor is bounded by the sum of its endpoint
    # squared differences from 1/sqrt(2), even if it is direct.
    add(c,2,D,n*d)
    if h == 1:
        add(c,1,D,n)
    elif h == 2:
        add(c,2,D,n)
        add(c,1,2,n)

def interval(sig):
    l = sum(n*max(0,lo[a]-hi[b])**2 for (a,b),n in sig)
    u = sum(n*(hi[a]-lo[b])**2 for (a,b),n in sig)
    return l,u

def build(deg,E,H,j,ones):
    # Put all marks on the first corridor, and separate consecutive special
    # vertices by length 2. Use length 4 for each remaining unmarked loop.
    G = nx.Graph()
    G.add_nodes_from(range(len(deg)))
    def fresh():
        x = len(G)
        G.add_node(x)
        return x
    marks = [fresh() for _ in range(j)]
    for i,(a,b) in enumerate(E):
        seq = [a]+(marks if i == 0 else [])+[b]
        for x,y in zip(seq,seq[1:]):
            middle = [fresh() for _ in range(3 if x == y else 1)]
            nx.add_path(G,[x]+middle+[y])
    for a,h in zip(list(range(len(deg)))+marks,list(H)+[1]*ones+[2]*(j-ones)):
        for _ in range(h):
            b = fresh()
            G.add_edge(a,b)
            a = b
    return G

for k in (2,3):
    ks = list(kernels(k))
    counts = [0]*(J+1)
    survivors = 0
    sigs = {}
    for deg,E in ks:
        ways = placements(E)
        for H in product(range(3),repeat=len(deg)):
            base = Counter()
            for d,h in zip(deg,H):
                vertex_budget(base,d,h)
            for j in range(J+1):
                if not j and not any(H):
                    continue
                Delta = max(max(d+int(h!=0) for d,h in zip(deg,H)),3 if j else 0)
                for ones in range(j+1):
                    w = ways[j]*comb(j,ones)
                    counts[j] += w
                    c = base.copy()
                    vertex_budget(c,2,1,ones)
                    vertex_budget(c,2,2,j-ones)
                    sig = tuple(sorted(c.items()))
                    if sig not in sigs:
                        sigs[sig] = (*interval(sig),(deg,E,H,j,ones))
                    if sigs[sig][1] > Delta*Q*Q:
                        survivors += w
    best = max(sigs,key=lambda s: sigs[s][1])
    lb,ub,example = sigs[best]
    assert all(s == best or u < lb for s,(l,u,ex) in sigs.items())
    B = sp.simplify(sum(n*(1/sp.sqrt(a)-1/sp.sqrt(b))**2 for (a,b),n in best))
    G = build(*example)
    pairs = Counter(tuple(sorted((G.degree[a],G.degree[b]))) for a,b in G.edges)
    R = sp.simplify(sum(n/sp.sqrt(a*b) for (a,b),n in pairs.items()))
    ecc = nx.eccentricity(G)
    assert sp.simplify(len(G)-2*R-B) == 0
    print("rank",k,"kernels",len(ks),"assignments by marks 0..5",counts,
          "total",sum(counts),"S>Delta screen survivors",survivors)
    print("exact maximum S",B,"certified enclosure numerators",(lb,ub),
          "over denominator",Q*Q)
    print("maximizer (core degrees, kernel edges, branch heights, marks, length-one marks)",
          example)
    print("n",len(G),"degree pairs",sorted(pairs.items()),"R",R,
          "eccentricity histogram",sorted(Counter(ecc.values()).items()),
          "1+R-r",sp.simplify(1+R-min(ecc.values())))
```
