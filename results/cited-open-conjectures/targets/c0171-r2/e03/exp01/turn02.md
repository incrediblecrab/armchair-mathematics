```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, isqrt, lcm
import networkx as nx

# Extend the exhaustive search through 11 edges. The atlas is still
# sufficient: every nonleaf kernel vertex has degree >=3, so b<=7.
# A 2/5 cutoff also allows a separate sharp minimum for cyclic kernels.
M = 11
Q = lcm(*range(1, 2*M+1)) * 10**8
cap = 2*Q//5
W = [0]+[isqrt(Q*Q//p) for p in range(1,(2*M)**2+1)]

def su(a,b):
    return Q//a + Q//b - 2*W[a*b]

def opts(t,k):
    if t == 'L':
        return [(3,)*i+(4,)*(k-i) for i in range(k+1)]
    return [(1,)*i+(2,)*j+(3,)*(k-i-j)
            for i in range(1+(k if t=='P' else 1))
            for j in range(k-i+1)]

def expand(b, slots, lens):
    g = [[] for _ in range(b)]
    for (t,u,v,k), bundle in zip(slots,lens):
        for length in bundle:
            z = v
            if t=='P':
                z = len(g)
                g.append([])
            x = u
            for _ in range(length-1):
                y = len(g)
                g.append([x])
                g[x].append(y)
                x = y
            g[x].append(z)
            g[z].append(x)
    return g

def bfs(g,s):
    d = [-1]*len(g)
    d[s] = 0
    q = [s]
    leaves = 0
    for u in q:
        nc = 0
        for v in g[u]:
            if d[v]<0:
                d[v] = d[u]+1
                q.append(v)
                nc += 1
        leaves += (nc==0 or (u==s and nc==1))
    return d[q[-1]],leaves

def orbits(sizes,perms):
    total = 0
    for p in perms:
        visited = 0
        fixed = 1
        for i,k in enumerate(sizes):
            if visited>>i & 1:
                continue
            fixed *= k
            while not (visited>>i & 1):
                visited |= 1<<i
                i = p[i]
        total += fixed
    assert total%len(perms)==0
    return total//len(perms)

def key_of(pairs,r):
    a = defaultdict(Fraction)
    a[1] = -r
    for (u,v),k in pairs.items():
        p = u*v
        h = max(i for i in range(1,isqrt(p)+1) if p%(i*i)==0)
        t = p//(h*h)
        a[t] += Fraction(k,h*t)
    return tuple(sorted((t,x) for t,x in a.items() if x))

# Columns: kernels, length orbits, kernel-pruned, orbit-pruned, BFS, hits.
rows = defaultdict(lambda:[0]*6)
near = [dict(),dict()]

def test(m,b,slots,group,d):
    L = sum(k for t,u,v,k in slots if t=='P')
    cyclic = int(m>=b+L)
    row = rows[m,cyclic]
    sizes = [k+1 if t=='L' else comb(k+2,2) if t=='P' else 2*k+1
             for t,u,v,k in slots]
    ways = orbits(sizes,group)
    row[0] += 1
    row[1] += ways
    B = max(max(d),L)-2
    bounds = []
    S = 0
    for t,u,v,k in slots:
        a,z = d[u], (1 if t=='P' else d[v])
        split = su(a,2)+su(2,z)
        direct = su(a,z)
        bounds.append((direct,split))
        S += k*(split if t=='L' else max(split,direct))
    if B*Q-S <= 2*cap:
        shortest = [((3,)*k if t=='L' else (1,)*k if t=='P'
                     else (1,)+(2,)*(k-1)) for t,u,v,k in slots]
        g = expand(b,slots,shortest)
        B = max(B,max(bfs(g,s)[1] for s in range(b))-2)
    if B*Q-S > 2*cap:
        row[2] += ways
        return
    choices = [opts(t,k) for t,u,v,k in slots]
    costs = []
    for (t,u,v,k), ch, (direct,split) in zip(slots,choices,bounds):
        costs.append([(sum(ls)-k,ls.count(1)*direct+(k-ls.count(1))*split)
                      for ls in ch])
    perms = [p for p in group if p!=tuple(range(len(slots)))]
    tested = 0
    for code in product(*(range(k) for k in sizes)):
        if any(tuple(code[i] for i in p)<code for p in perms):
            continue
        tested += 1
        n = b+L
        S = 0
        for ch,i in zip(costs,code):
            extra,c = ch[i]
            n += extra
            S += c
        if (B+(n-B)%2)*Q-S > 2*cap:
            row[3] += 1
            continue
        lens = [ch[i] for ch,i in zip(choices,code)]
        g = expand(b,slots,lens)
        assert len(g)==n and all(u not in ns and len(ns)==len(set(ns))
                                 for u,ns in enumerate(g))
        ecc = [bfs(g,u)[0] for u in range(n)]
        r = min(ecc)
        row[4] += 1
        edges = [(u,v) for u,ns in enumerate(g) for v in ns if u<v]
        pairs = Counter(tuple(sorted((len(g[u]),len(g[v])))) for u,v in edges)
        lo = sum(c*W[a*z] for (a,z),c in pairs.items()) - r*Q
        hi = lo + sum(c for (a,z),c in pairs.items() if W[a*z]**2*a*z<Q*Q)
        if lo < 0 <= hi:
            import sympy as sp
            negative = bool(sum(c/sp.sqrt(a*z) for (a,z),c in pairs.items()) < r)
        else:
            negative = hi<0
        if negative:
            row[5] += 1
            print("STRICT HIT",edges,ecc,pairs,key_of(pairs,r),flush=True)
        if lo<=cap:
            key = key_of(pairs,r)
            if key not in near[cyclic]:
                near[cyclic][key] = [0,lo,hi,(m,slots,lens,edges,ecc,dict(pairs))]
            rec = near[cyclic][key]
            rec[0] += 1
            rec[1],rec[2] = max(lo,rec[1]),min(hi,rec[2])
    assert tested==ways

# Enumerate internal parallel multiplicities first. Loops and pendants
# then decorate each vertex, meeting the remaining degree deficit locally.
def enumerate_support(H):
    b = len(H)
    es = sorted(tuple(sorted(e)) for e in H.edges())
    s = len(es)
    pos = ([('P',u,u) for u in range(b)]+[('L',u,u) for u in range(b)]
           +[('E',u,v) for u,v in es])
    index = {x:i for i,x in enumerate(pos)}
    aut = [tuple(index[t,min(p[u],p[v]),max(p[u],p[v])] for t,u,v in pos)
           for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    k = [0]*(2*b)+[1]*s
    def decorate(u,left,remaining,req,deg):
        if u==b:
            sig = tuple(k)
            stabilizer = []
            for p in aut:
                image = tuple(sig[i] for i in p)
                if image<sig:
                    return
                if image==sig:
                    stabilizer.append(p)
            active = [i for i in range(len(k)) if k[i]]
            idx = {i:j for j,i in enumerate(active)}
            group = {tuple(idx[p[i]] for i in active) for p in stabilizer}
            test(M-left,b,[(*pos[i],k[i]) for i in active],group,deg)
            return
        remaining -= (req[u]+1)//2
        old = deg[u]
        for cost in range((req[u]+1)//2,left-remaining+1):
            # cost=p+l, degree increment=p+2l=cost+l
            for loops in range(max(0,req[u]-cost),cost+1):
                k[u],k[b+u] = cost-loops,loops
                deg[u] = old+cost+loops
                decorate(u+1,left-cost,remaining,req,deg)
        deg[u] = old
        k[u]=k[b+u]=0
    for ex in range(M-s+1 if s else 1):
        for extras in combinations_with_replacement(range(s),ex):
            deg = [H.degree(u) for u in range(b)]
            for j in extras:
                u,v = es[j]
                deg[u] += 1
                deg[v] += 1
                k[2*b+j] += 1
            req = [max(0,3-z) for z in deg]
            remaining = sum((x+1)//2 for x in req)
            if remaining<=M-s-ex:
                decorate(0,M-s-ex,remaining,req,deg)
            for j in extras:
                k[2*b+j] -= 1

atlas = nx.graph_atlas_g()
for b in range(1,2*M//3+1):
    for H in atlas:
        if len(H)==b and H.number_of_edges()<=M and nx.is_connected(H):
            enumerate_support(nx.convert_node_labels_to_integers(H))
    print("finished support order",b,flush=True)

print("m kernels length_orbits kernel_pruned orbit_pruned bfs hits")
for m in sorted({m for m,c in rows}):
    row = [sum(rows[m,c][i] for c in (0,1)) for i in range(6)]
    assert row[1]==sum(row[2:5])
    print(m,*row)
assert sum(row[0] for (m,c),row in rows.items() if m<=9)==6451
assert sum(row[1] for (m,c),row in rows.items() if m<=9)==10901922
for c in (0,1):
    total = [sum(row[i] for (m,j),row in rows.items() if j==c) for i in range(6)]
    print(("TREE","CYCLIC")[c],"totals",total)
    a = sorted(near[c].items(),key=lambda z:z[1][2])
    key,(count,lo,hi,witness) = a[0]
    assert hi<=cap and all(hi<z[1][1] for z in a[1:])
    print("sharp gap (radicand,coefficient)",key,"minimizing length orbits",count)
    print("witness: kernel size, slots, lengths, edges, eccentricities, degree pairs",witness)
```
