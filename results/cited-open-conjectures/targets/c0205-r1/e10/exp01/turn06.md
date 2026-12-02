```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
import networkx as nx

# Coverage audit: compare orbit-stabilizer weights with a labelled count that
# uses neither NetworkX nor any isomorphism/orbit generator.
@cache
def labelled(x, y, c):
    if not c:
        return int(x == y == 0)
    if x + y < c:
        return 0
    ans = 0
    for a in range(x+1):
        for b in range(y+1):
            if a+b == 1:
                tree = 1
            elif a and b:
                tree = a**(b-1) * b**(a-1)
            else:
                continue
            if x:
                if not a:
                    continue
                choose = comb(x-1,a-1) * comb(y,b)
            else:
                if not b:
                    continue
                choose = comb(y-1,b-1)
            ans += choose * tree * labelled(x-a,y-b,c-1)
    return ans

types = {}
for n in range(1,14):
    table = {}
    for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        depth = nx.single_source_shortest_path_length(g,0)
        for flip in range(2):
            col = {v:(d+flip)%2 for v,d in depth.items()}
            x = sum(c == 0 for c in col.values())
            y = n-x
            if x>7 or y>8:
                continue
            @cache
            def rooted(v,p):
                children = [rooted(w,v) for w in g[v] if w != p]
                codes = sorted(k for k,_ in children)
                aut = prod(h for _,h in children) * prod(factorial(f) for f in Counter(codes).values())
                return (str(col[v])+"("+''.join(codes)+")", aut)
            roots = [rooted(v,-1) for v in g]
            key, stab = min(roots)
            orbit = sum(k==key for k,h in roots)
            assert all(h==stab for k,h in roots if k==key)
            item = (key,x,y,orbit*stab)
            assert table.setdefault(key,item) == item
            rooted.cache_clear()
    types[n] = list(table.values())

orbits = weighted = 0
for a in range(1,6):
    for b in range(a,(15-a)//2+1):
        c = 15-a-b
        for i,A in enumerate(types[a]):
            for j,B in enumerate(types[b]):
                if a==b and j<i:
                    continue
                for k,C in enumerate(types[c]):
                    if b==c and k<j:
                        continue
                    triple = (A,B,C)
                    if sum(t[1] for t in triple)!=7:
                        continue
                    aut = prod(t[3] for t in triple) * prod(factorial(f) for f in Counter(t[0] for t in triple).values())
                    count, rem = divmod(factorial(7)*factorial(8),aut)
                    assert rem==0
                    orbits += 1
                    weighted += count
independent = labelled(7,8,3)
assert weighted == independent and orbits == 4385
print("colour-preserving orbits, sum of labelled multiplicities, independent count:", orbits, weighted, independent)

# Audit the attainer whose forest satisfies the earlier component bound.
rows = [226,2145,4184,8276,39,27,43,7171,26116,22660,25348,20632,2480,1864,10048]
V = range(15)
A = [(u,v) for u in V for v in V if rows[u]>>v&1]
cols = [sum(1<<u for u,v in A if v==j) for j in V]
deg = [(r.bit_count(),c.bit_count()) for r,c in zip(rows,cols)]
assert all(u!=v for u,v in A)
print("degree pairs (out,in):",deg,"matching:",[(u,v) for u,v in A if u<7<=v])
F=(1<<15)-1
def reach(adj,u,live):
    seen=front=1<<u
    while front:
        r=0
        while front:
            a=front&-front
            r|=adj[a.bit_length()-1]
            front^=a
        front=r&live&~seen
        seen|=front
    return seen
def strong(out,inc,live):
    u=(live&-live).bit_length()-1
    return reach(out,u,live)==live and reach(inc,u,live)==live
sets=[(S,F^sum(1<<i for i in S)) for s in range(4) for S in combinations(V,s)]
assert len(sets)==576 and all(strong(rows,cols,live) for _,live in sets)
counts=Counter()
for u,v in A:
    out=rows.copy(); inc=cols.copy()
    out[u]^=1<<v; inc[v]^=1<<u
    bad=[S for S,live in sets if not strong(out,inc,live)]
    counts[u>=7>v,bool(bad)]+=1
    if u>=7>v and bad:
        S=bad[0]; live=F^sum(1<<i for i in S)
        L=reach(out,u,live); R=live^L
        assert [(a,b) for a,b in A if L>>a&1 and R>>b&1]==[(u,v)]
        print("heavy critical",u,v,"all separating sets",bad,"L for first",list(i for i in V if L>>i&1))
print("checks per graph",len(sets),"arc-deleted graphs",len(A),"counts by (heavy,critical)",sorted(counts.items()))
```
