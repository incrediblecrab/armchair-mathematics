```python
from pathlib import Path
import tempfile, os

work = Path(tempfile.mkdtemp(prefix="d9experiment-", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
import itertools as it
from collections import Counter
import networkx as nx

D = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in D.edges())
ei = {e:i for i,e in enumerate(E)}
def idx(u,v): return ei[tuple(sorted((u,v)))]
F = [t for t in it.combinations(range(12),3) if all(D.has_edge(u,v) for u,v in it.combinations(t,2))]
B = [tuple(i for i,t in enumerate(F) if u in t and v in t) for u,v in E]
assert len(F)==20 and all(len(b)==2 for b in B)
inc = [sum(1<<i for i,e in enumerate(E) if u in e) for u in range(12)]
ALL = (1<<30)-1
aut = [tuple(idx(a[u],a[v]) for u,v in E) for a in nx.isomorphism.GraphMatcher(D,D).isomorphisms_iter()]
def tables(a):
    t = []
    for j in range(0,30,10):
        d = [0]
        for k in range(j,j+10):
            d += [x | 1<<a[k] for x in d]
        t.append(d)
    return t
tab = [tables(a) for a in aut]
def image(t,s):
    return t[0][s&1023] | t[1][s>>10&1023] | t[2][s>>20]
cuts = []
for k in (3,5):
    for shore in it.combinations(range(12),k):
        s = 0
        for u in shore: s ^= inc[u]
        cuts.append(s)
def matching_enum(s):
    if not s:
        yield 0
        return
    u=(s&-s).bit_length()-1
    for v in D[u]:
        if (s>>v)&1:
            for m in matching_enum(s^(1<<u)^(1<<v)):
                yield m | (1<<idx(u,v))
PM=list(matching_enum(4095))
def parity_reps():
    # A spanning tree has a unique completion of any cotree assignment.
    edges=list(nx.bfs_edges(D,0))
    tree={idx(u,v) for u,v in edges}
    rows=[]
    for j in range(30):
        if j in tree: continue
        u,v=E[j]
        path=nx.shortest_path(nx.Graph(edges),u,v)
        rows.append((1<<j) | sum(1<<idx(a,b) for a,b in zip(path,path[1:])))
    reps=[]
    seen=set()
    p=PM[0]
    for i in range(1<<len(rows)):
        if i: p ^= rows[(i&-i).bit_length()-1]
        if p in seen: continue
        orb={image(t,p) for t in tab}
        reps.append((min(orb),len(orb)))
        seen.update(orb)
    assert len(seen)==1<<19
    return sorted(reps)
T=[sum(1<<j for j in t) for t in it.combinations(range(7),3)]
allow={l:[sum(1<<j for j,y in enumerate(T) if
              ( (x&y).bit_count()<=l//2 if l%2 else 3-(x&y).bit_count()<=l//2 ))
          for x in T] for l in range(10)}
def color(L):
    nbr=[[] for _ in F]
    for (a,b),l in zip(B,L):
        if l>=6: continue
        nbr[a].append((b,allow[l]))
        nbr[b].append((a,allow[l]))
    dom=[(1<<35)-1]*20
    dom[0]=1
    def prop(d,stack):
        while stack:
            a=stack.pop()
            v=d[a]
            for b,rel in nbr[a]:
                if v.bit_count()==1: w=rel[v.bit_length()-1]
                else:
                    w=0
                    z=v
                    while z and w&d[b]!=d[b]:
                        bit=z&-z
                        w |= rel[bit.bit_length()-1]
                        z-=bit
                h=d[b]&w
                if not h: return False
                if h!=d[b]:
                    d[b]=h
                    stack.append(b)
        return True
    def go(d):
        a=min((a for a in range(20) if d[a]&(d[a]-1)),
              key=lambda a:(d[a].bit_count(),-len(nbr[a])),default=-1)
        if a<0: return [T[z.bit_length()-1] for z in d]
        z=d[a]
        while z:
            bit=z&-z
            z-=bit
            h=d.copy()
            h[a]=bit
            if prop(h,[a]):
                ans=go(h)
                if ans: return ans
    ans=go(dom) if prop(dom,[0]) else None
    if ans:
        for (u,v),l in zip(B,L):
            c=(ans[u]&ans[v]).bit_count()
            assert (2*c+1<=l if l%2 else 2*(3-c)<=l)
    return ans
'''
(work/"base.py").write_text(src)
exec(src)
print("automorphisms, perfect matchings, minimum nontrivial odd cut:", len(aut),len(PM), min(s.bit_count() for s in cuts), flush=True)
R=parity_reps()
(work/"parities.txt").write_text("".join(f"{p} {n}\n" for p,n in R))
print("parity orbit counts by number of odd edges:",sorted(Counter(p.bit_count() for p,n in R).items()),flush=True)

# For p=all ones, x has degree two and the odd-shore constraints
# are redundant. Extreme points consist of doubled isolated edges
# and vertex-disjoint odd cycles, all covering the twelve vertices.
pieces=[[] for _ in D]
for j,(u,v) in enumerate(E):
    pieces[min(u,v)].append(((1<<u)|(1<<v),1<<j,0))
def cycles(path,vs,es):
    u=path[-1]
    for v in D[u]:
        if v==path[0] and len(path)>=3 and len(path)%2 and path[1]<u:
            pieces[v].append((vs,0,es | (1<<idx(u,v))))
        if v>path[0] and not vs&(1<<v) and len(path)<11:
            cycles(path+[v],vs|(1<<v),es|(1<<idx(u,v)))
for u in D: cycles([u],1<<u,0)
def covers(left,a,b):
    if not left:
        yield (a,b)
        return
    u=(left&-left).bit_length()-1
    for vs,m,c in pieces[u]:
        if vs&left==vs:
            yield from covers(left^vs,a|m,b|c)
verts=set(covers(4095,0,0))
n=len(verts)
hist=Counter()
failed=[]
while verts:
    a,b=verts.pop()
    orb={(image(t,a),image(t,b)) for t in tab}
    verts.difference_update(orb)
    L=[1+4*((a>>j)&1)+2*((b>>j)&1) for j in range(30)]
    ans=color(L)
    hist[(a.bit_count(),bool(ans))]+=1
    if not ans: failed.append((a,b))
print("all-odd continuous vertices:",n,"orbit counts by (number of doubled edges, verified 7:3):",sorted(hist.items()))
print("uncertified vertex orbits:",failed[:20])
```
