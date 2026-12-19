```python
import itertools as it, time
from collections import defaultdict
from functools import lru_cache
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

cycles = set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q = P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            cycles.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
def compositions(n,k):
    if k==1:
        if n>=1: yield (n,)
    else:
        for j in range(1,n-k+2):
            for r in compositions(n-j,k-1): yield (j,)+r

# Forbidden assignments on chordless core cycles, indexed by their exact unit edges.
tabs = []
for I in sorted(cycles,key=lambda q:(len(q),q)):
    t = defaultdict(set)
    for n in (3,5,7):
        for q in compositions(n,len(I)):
            a = [{1:4,2:1,3:3,4:2,5:2}[v] for v in q]
            f = sum(1<<i for i,l in zip(I,a) if l==4)
            t[f].add(tuple((i,l) for i,l in zip(I,a) if l!=4))
    tabs.append((sum(1<<i for i in I),t))

def count_profiles(s):
    J = list(bits(((1<<30)-1)^s))
    n = len(J)
    # Exact reduced ternary decision diagrams. Terminals 0/1 denote false/true.
    row = [(n,0,0,0),(n,1,1,1)]
    uniq = {}
    def node(k,a,b,c):
        if a==b==c: return a
        z = (k,a,b,c)
        w = uniq.get(z)
        if w is None:
            if len(row)>=600000: raise MemoryError("MDD node cap")
            w = len(row); row.append(z); uniq[z] = w
        return w
    @lru_cache(maxsize=250000)
    def neg(a):
        if a<2: return 1-a
        k,x,y,z = row[a]
        return node(k,neg(x),neg(y),neg(z))
    @lru_cache(maxsize=350000)
    def meet0(a,b):
        if a==0: return 0
        if a==1 or a==b: return b
        ka,*ra = row[a]; kb,*rb = row[b]
        k = min(ka,kb)
        if ka>k: ra = [a]*3
        if kb>k: rb = [b]*3
        return node(k,*(meet(x,y) for x,y in zip(ra,rb)))
    def meet(a,b): return meet0(min(a,b),max(a,b))
    def join(a,b): return neg(meet(neg(a),neg(b)))
    @lru_cache(None)
    def size(a):
        if a<2: return a
        k,*r = row[a]
        return sum(3**(row[b][0]-k-1)*size(b) for b in r)
    def total(a): return 3**row[a][0]*size(a)

    forbidden = set(); one = defaultdict(set); two = defaultdict(set)
    for cm,t in tabs:
        f = cm&s; rem = list(bits(cm^f))
        forbidden.update(t.get(f,()))
        for i in rem: one[i].update(t.get(f|1<<i,()))
        if s.bit_count()==5:
            for i,j in it.combinations(rem,2): two[i,j].update(t.get(f|1<<i|1<<j,()))

    # Choose a variable order with a small frontier in the active predicates.
    links = {i:set() for i in J}
    def link(I):
        for i in I: links[i].update(set(I)-{i})
    for term in forbidden: link([i for i,l in term])
    for i,ts in one.items():
        for term in ts: link([i]+[j for j,l in term])
    picked = set(); order = []
    while len(order)<n:
        def score(i):
            new = picked|{i}
            return (sum(bool(links[j]-new) for j in new),-len(links[i]&picked),len(links[i]),i)
        i = min((j for j in J if j not in picked),key=score)
        order.append(i); picked.add(i)
    pos = {i:j for j,i in enumerate(order)}
    @lru_cache(None)
    def cube(term):
        a = 1
        for k,l in sorted(((pos[i],l) for i,l in term),reverse=True):
            r = [0,0,0]; r[l-1] = a
            a = node(k,*r)
        return a
    def avoids(terms):
        a = 1
        for b in sorted((cube(t) for t in terms),key=lambda x:-row[x][0]):
            a = meet(a,neg(b))
        return a

    try:
        eligible = avoids(forbidden)
        # A failed single cannot be rescued by a second 3->4: the short
        # witness uses no even length-6 branch, and length 3 only shortens.
        single = {i:meet(cube(((i,3),)),avoids(one[i])) for i in J}
        def union_live(items):
            a = 0
            for b in sorted(items,key=lambda x:-row[x][0]):
                a = join(a,meet(eligible,b))
            return a
        any1 = union_live(single.values())
        N = total(eligible); S = total(any1)
        if s.bit_count()==6:
            # Every eligible seven-unit skeleton is branching, disconnected,
            # or a single path. A connected nonbranching 7-cycle is ineligible.
            return N,N-S,S,S,len(row)

        safe = []
        for i in J:
            H = nx.Graph([E[j] for j in bits(s|1<<i)])
            deg = [v for _,v in H.degree()]
            if max(deg)>2 or (nx.is_connected(H) and deg.count(1)==2):
                safe.append(single[i])
        known = union_live(safe)
        # Every eligible simultaneous pair reaches the discharged size seven.
        # Once both singles pass, only short cycles using BOTH changed edges matter.
        for i,j in it.combinations(J,2):
            a = meet(eligible,meet(single[i],single[j]))
            if a:
                a = meet(a,avoids(two[i,j]))
                known = join(known,a)
        K = total(known)
        assert 0 <= K <= S <= N
        return N,N-S,K,S,len(row)
    finally:
        size.cache_clear(); cube.cache_clear(); meet0.cache_clear(); neg.cache_clear()

print("s, eligible, absolutely unpromotable, certified-covered lower, covered upper, MDD nodes, seconds",flush=True)
for s in (1740,1862,1866,620,678,529414,9424,37016):
    t = time.monotonic()
    try: print(s,*count_profiles(s),round(time.monotonic()-t,2),flush=True)
    except MemoryError as e: print(s,str(e),round(time.monotonic()-t,2),flush=True)
```
