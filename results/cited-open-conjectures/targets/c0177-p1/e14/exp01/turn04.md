```python
from itertools import combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.solvers import Glucose3
import time, json, zlib, base64

# Runs do not share files. Recover cap identities, not just their number:
# first identify which caps actually fail a D-free closure against C5.
start = time.monotonic()
em = nx.algorithms.isomorphism.categorical_edge_match("m", 0)
def kernels(n):
    seen, groups = set(), defaultdict(list)
    for T in nx.nonisomorphic_trees(n):
        if max(dict(T.degree()).values()) > 3:
            continue
        tree = [tuple(sorted(e)) for e in T.edges()]
        def rec(s, es):
            if s:
                for i in range(1,len(s)):
                    if i==1 or s[i]!=s[i-1]:
                        rec(s[1:i]+s[i+1:], es+[(s[0],s[i])])
                return
            t = tuple(sorted(tree+es))
            if t in seen: return
            seen.add(t)
            G = nx.Graph()
            for (a,b),m in Counter(t).items(): G.add_edge(a,b,m=m)
            h = tuple(sorted((G.has_edge(a,a),tuple(sorted(e["m"] for _,_,e in G.edges(a,data=True)))) for a in G))
            if not any(nx.is_isomorphic(G,F,edge_match=em) for F in groups[h]):
                groups[h].append(G)
        rec([v for v in range(n) for _ in range(3-T.degree(v))],[])
    return [G for L in groups.values() for G in L]

def census():
    yield 5,list(nx.cycle_graph(5).edges())
    for n in (2,4,6,8):
        for G in kernels(n):
            pairs=sorted(tuple(sorted(e)) for e in G.edges())
            mult=[G[a][b]["m"] for a,b in pairs]
            maps={tuple(pairs.index(tuple(sorted((f[a],f[b])))) for a,b in pairs)
                  for f in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=em).isomorphisms_iter()}
            @lru_cache(None)
            def choices(i,budget):
                if i==len(pairs): return [()] if budget==0 else []
                a,b=pairs[i]; out=[]
                for t in combinations_with_replacement(range(2 if a==b else 0,budget+1),mult[i]):
                    if sum(t)<=budget and t.count(0)<=1:
                        out.extend((t,)+s for s in choices(i+1,budget-sum(t)))
                return out
            seen=set()
            for t in choices(0,5):
                if t in seen: continue
                seen.update(tuple(t[i] for i in p) for p in maps)
                E=[]; v=n
                for (a,b),group in zip(pairs,t):
                    for k in group:
                        path=[a,*range(v,v+k),b]
                        E.extend(zip(path,path[1:])); v+=k
                yield n+5,E
            choices.cache_clear()

# Use an incremental solver per cap against every cyclic order of the
# opposite pentagon. The switch variable enables exactly the clauses
# for its particular pentagon, including distances across multiple joins.
cycles=[(0,)+s for s in permutations((1,2,3,4)) if s[0]<s[-1]]
assert len(cycles)==12
def failures(n,E):
    N=n+5
    adj=[0]*N
    def add(A,u,v):
        A[u]|=1<<v; A[v]|=1<<u
    for u,v in E: add(adj,u,v)
    ports=[v for v in range(n) if adj[v].bit_count()==2]
    assert len(ports)==5
    for i,p in enumerate(ports): add(adj,p,n+i)
    def conflicts(A):
        out=set()
        for v in range(N):
            one=A[v]; two=one|(1<<v)
            x=one
            while x:
                bit=x&-x; two|=A[bit.bit_length()-1]; x-=bit
            three=two; x=two&~one&~(1<<v)
            while x:
                bit=x&-x; three|=A[bit.bit_length()-1]; x-=bit
            for c,S in enumerate((one,one,two,three)):
                x=S&((1<<v)-1)
                while x:
                    bit=x&-x
                    out.add((-(4*v+c+1),-(4*(bit.bit_length()-1)+c+1)))
                    x-=bit
        return out
    base=conflicts(adj)
    with Glucose3(bootstrap_with=list(base)) as sol:
        for v in range(N):
            cs=[4*v+c+1 for c in range(4)]
            sol.add_clause(cs)
            for i,a in enumerate(cs):
                for b in cs[:i]: sol.add_clause([-a,-b])
        for v in ports+list(range(n,N)): sol.add_clause([-(4*v+4)])
        fail=0
        for j,cy in enumerate(cycles):
            A=adj.copy()
            for i in range(5): add(A,n+cy[i],n+cy[i-1])
            gate=4*N+1+j
            for a,b in conflicts(A)-base: sol.add_clause([-gate,a,b])
            if not sol.solve(assumptions=[gate]): fail+=1
            sol.add_clause([-gate])
        return fail

res=[]; size=Counter(); bad=Counter(); spec=Counter()
for n,E in census():
    size[n]+=1
    f=failures(n,E)
    spec[f]+=1
    if f:
        G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
        g=nx.to_graph6_bytes(G,header=False).strip().decode()
        res.append(g); bad[n]+=10*f
assert list(sorted(size.items()))==[(5,1),(7,6),(9,52),(11,536),(13,6374)]
print("Census:",sorted(size.items()))
print("Number of caps by failing cyclic orders out of 12:",sorted(spec.items()))
print("D-free failures vs fixed pentagon, all 120 bijections, by other cap order:",sorted(bad.items()))
print("Distinct cap representatives incident to these failures:",len(res))
print("Portable cap list, zlib+base85 newline-delimited graph6:",
      base64.b85encode(zlib.compress("\n".join(res).encode(),9)).decode())
print("Seconds:",round(time.monotonic()-start,2))
```
