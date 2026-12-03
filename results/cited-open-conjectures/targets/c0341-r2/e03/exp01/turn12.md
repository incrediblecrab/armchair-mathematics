```python
import itertools as it
import time
from collections import Counter, defaultdict
from functools import cache
import networkx as nx
from pysat.solvers import Solver

# Test an upper certificate for arbitrary planar two-block gluings. If the
# first block has a C5-coloring, its restriction to a facial C7 is a walk
# with six forward steps and one backward step (up to reversing C5).
# Test whether any such boundary can be prescribed on ANY C7 of the second
# block, as a C5-coloring, or at least as a (5:2)-coloring.
start = time.monotonic()
def edge(u,v):
    return min(u,v),max(u,v)

def cycles(g,limit):
    def dfs(p):
        for v in g[p[-1]]:
            if v==p[0] and len(p)>=3 and p[1]<p[-1]:
                yield p
            if len(p)<limit and v>p[0] and v not in p:
                yield from dfs(p+(v,))
    return [f for u in g for f in dfs((u,))]

blocks=[]
g=nx.cycle_graph(5)
known=((0,13),(2,16),(3,4),(5,6),(8,9))
for t,a in enumerate((0,2,5,8),1):
    x,y=g[a]
    n=len(g)
    g.remove_node(a)
    nx.add_path(g,(a,n,n+1,n+2))
    g.add_edges_from(it.product((x,y),(a,n+2)))
    ps=[frozenset(edge(v,f[i-1]) for i,v in enumerate(f)) for f in cycles(g,5) if len(f)==5]
    H=set()
    def hit(s):
        p=next((q for q in ps if q.isdisjoint(s)),None)
        if p is None:
            assert len(s)==t+1
            H.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in p:
                hit(s|{e})
    hit(set())
    for F in sorted(H,key=lambda f:(f!=known,f)):
        h=g.copy()
        for u,v in F:
            n=len(h)
            h.remove_edge(u,v)
            nx.add_path(h,(u,n,n+1,v))
        if any(t==b[0] and nx.is_isomorphic(h,b[2]) for b in blocks):
            continue
        cs=cycles(h,7)
        assert not any(len(f) in (3,5) for f in cs)
        heps=sorted(f for f in cs if len(f)==7)
        assert len(heps)>=4*t
        blocks.append((t,F,h,heps))

# Use the induced pentagon 0--1--2--3--4--0 in the Petersen graph on pairs.
colors=[frozenset((i,(i+2)%5)) for i in range(5)]
colors+= [frozenset(p) for p in it.combinations(range(5),2) if frozenset(p) not in colors]
assert len(colors)==10 and all(colors[i].isdisjoint(colors[(i+1)%5]) for i in range(5))
def formula(h,q):
    def X(v,i):
        return 1+q*v+i
    cs=[]
    for v in h:
        cs.append([X(v,i) for i in range(q)])
        cs.extend([-X(v,i),-X(v,j)] for i,j in it.combinations(range(q),2))
    for u,v in h.edges:
        cs.extend([-X(u,i),-X(v,j)] for i,j in it.product(range(q),repeat=2)
                  if colors[i]&colors[j])
    return cs

def pattern(j):
    s=0
    out=[]
    for i in range(7):
        out.append(s)
        s=(s+(1 if i!=j else -1))%5
    assert s==0
    return tuple(out)
patterns=[pattern(j) for j in range(7)]
def table(h,heps,q):
    out=[]
    with Solver(name='g4',bootstrap_with=formula(h,q)) as sol:
        for f in heps:
            row=0
            for j,word in enumerate(patterns):
                if sol.solve(assumptions=[1+q*v+i for v,i in zip(f,word)]):
                    soln={v for v in sol.get_model() if v>0}
                    col=[next(i for i in range(q) if 1+q*v+i in soln) for v in range(len(h))]
                    assert all(colors[col[u]].isdisjoint(colors[col[v]]) for u,v in h.edges)
                    assert tuple(col[v] for v in f)==word
                    row |= 1<<j
            out.append(row)
    return out

S=Counter()
possible=Counter()
for i,(t,F,h,fs) in enumerate(blocks):
    c=table(h,fs,5)
    p=table(h,fs,10)
    assert all(x&y==x for x,y in zip(c,p))
    has=any(c)
    assert all(bool(x)==has for x in c)
    hist=Counter((x.bit_count(),y.bit_count()) for x,y in zip(c,p))
    possible[has]+=1
    S.update(hist)
    print("class, t, C7 count, (C5-extendible defect positions, Petersen-extendible) histogram:",
          i,t,len(fs),dict(sorted(hist.items())),flush=True)
print("C5-colorable block classes, all-C7 histogram:",dict(possible),dict(sorted(S.items())),
      "elapsed",round(time.monotonic()-start,1),flush=True)

# If all positions extend on every C7 of B, a C5-coloring of A extends
# to every planar odd-girth-seven injective union A+B. In its embedding,
# take a face boundary f of A and the marked vertices f meeting B. Between
# consecutive marks, the arc is an edge of B or its interior avoids B in
# a face of B. Every such face is a heptagon. The two B-face paths between
# arc endpoints have opposite parity and sum to seven. The two f paths
# also sum to seven. If the even lengths differed, a mixed odd walk of
# length <7 would result. Replace each arc by the same-length B path.
# With >=2 marks this gives a closed 7-walk in B, necessarily a simple
# C7. A boundary extension on that C7 can now color all B vertices inside
# f. Different faces of A can use independent extensions. With 0 or 1
# mark, an arbitrary coloring of B suffices, up to relabeling colors.
```
