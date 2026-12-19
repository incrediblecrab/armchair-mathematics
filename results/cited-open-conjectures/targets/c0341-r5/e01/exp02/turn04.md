```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx

# Go beyond four insertions by testing the alternating boundary law.
# A minimal disk obstructing that law can be folded at a bounded 4- or 6-face
# (odd-girth-preserving folding lemma). If two rim vertices are merged, they
# have the same parity; the two resulting shorter rim walks split at the fold.
# In a remaining simple disk with b=4 or 6 and <=12 interiors, every bounded
# face has length >=7, so 5e <= 7n-b-7 and e-n <=4. Collapsing the two rim
# parity classes to an edge gives a triangle-free Q on <=14 vertices with
# e(Q)-v(Q)<=3. First enumerate EVERY minimal obstruction that could occur
# in Q. The next step is to check whether the obstructions lift to valid rims.

colors = [s for s in range(32) if s.bit_count()==2]
G5 = [tuple(colors.index(sum(1<<p[j] for j in range(5) if x>>j&1))
            for x in colors) for p in permutations(range(5))]
def assignments(k):
    def rec(q,grp):
        if len(q)==k:
            yield q
            return
        seen=set()
        for x in range(10):
            if x not in seen:
                seen.update(p[x] for p in grp)
                yield from rec(q+(x,),[p for p in grp if p[x]==x])
    return list(rec((),G5))

# Label 1,2,3 means one chain of that length, and 4 means parallel chains
# of lengths 2 and 3. A length >=4 has unrestricted Petersen endpoints.
# Equal chain lengths are redundant. Lengths 1+2 give a triangle, and
# length 3 adds no restriction alongside length 1.
def tables(k):
    q=assignments(k)
    full=(1<<len(q))-1
    R={}
    for i,j in combinations(range(k),2):
        eq=sum(1<<a for a,t in enumerate(q) if t[i]==t[j])
        dis=sum(1<<a for a,t in enumerate(q) if not colors[t[i]]&colors[t[j]])
        R[i,j]=(full,dis,full^dis,full^eq,full^(dis|eq))
    return full,R

def expanded(k,E,labels):
    ed=[]
    n=k
    for (u,v),x in zip(E,labels):
        for d in ((2,3) if x==4 else (x,)):
            path=(u,)+tuple(range(n,n+d-1))+(v,)
            ed.extend(zip(path,path[1:]))
            n+=d-1
    return n,ed

out=[]
stats=Counter()
atlas=nx.graph_atlas_g()
for k in range(2,7):
    full,lookup=tables(k)
    for G in atlas:
        if len(G)!=k or G.number_of_edges()>k+3 or min(dict(G.degree()).values())<2:
            continue
        if not nx.is_biconnected(G):
            continue
        E=sorted(tuple(sorted(e)) for e in G.edges())
        m=len(E)
        R=[lookup[e] for e in E]
        ix={e:i for i,e in enumerate(E)}
        tri=[tuple(ix[e] for e in combinations(q,2))
             for q in combinations(range(k),3) if all(e in ix for e in combinations(q,2))]
        aut=[tuple(ix[tuple(sorted((p[u],p[v])))] for u,v in E)
             for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        seen=set()
        for nd in range(k+4-m):
            for dup in combinations(range(m),nd):
                deg=dict(G.degree())
                for j in dup:
                    for v in E[j]:
                        deg[v]+=1
                if min(deg.values())<3:
                    continue
                single=[j for j in range(m) if j not in dup]
                if any(tuple(sorted(p[j] for j in dup))<dup for p in aut):
                    continue
                for a in product((1,2,3),repeat=len(single)):
                    if k+3*nd+sum(a)-len(a)>14:
                        continue
                    d=[4]*m
                    for j,x in zip(single,a):
                        d[j]=x
                    if any(d[i]==d[j]==d[l]==1 for i,j,l in tri):
                        continue
                    stats['tested triangle-free labeled kernels']+=1
                    pre=[full]
                    for j,x in enumerate(d):
                        pre.append(pre[-1]&R[j][x])
                    if pre[-1]:
                        continue
                    # Minimality under breaking ANY chain. Dangling subpaths
                    # can always be colored once its intact constraints hold.
                    suf=full
                    for j in reversed(range(m)):
                        other=pre[j]&suf
                        if not other or (d[j]==4 and not (other&R[j][2] and other&R[j][3])):
                            break
                        suf &= R[j][d[j]]
                    else:
                        canonical=min(tuple(d[i] for i in p) for p in aut)
                        if canonical in seen:
                            continue
                        seen.add(canonical)
                        n,ed=expanded(k,E,canonical)
                        H=nx.Graph(ed)
                        assert len(H)==n and nx.is_biconnected(H)
                        assert not sum(nx.triangles(H).values())
                        pent=set()
                        for v in H:
                            def walk(q):
                                if len(q)==5:
                                    if H.has_edge(q[-1],v):
                                        pent.add(frozenset(q))
                                    return
                                for u in H[q[-1]]:
                                    if u>v and u not in q:
                                        walk(q+(u,))
                            walk((v,))
                        out.append((k,tuple((u,v,x) for (u,v),x in zip(E,canonical))))
                        stats['minimal obstructions with no pentagon']+=not pent
                        print('H',len(out)-1,'n,m',n,len(ed),'distinct pentagon vertex sets',len(pent),
                              'kernel',out[-1],flush=True)

# No loop kernels are missing: a minimal obstruction is 2-connected since
# disjoint blocks glue at a vertex by a palette permutation; a lone cycle
# of length >=4 is colorable. Two branch vertices alone cannot both have
# degree >=3 with the nonredundant permitted bundles.
print('obstructions by (order,edge excess):',
      sorted(Counter((n,len(ed)-n) for k,X in out
                     for n,ed in [expanded(k,[(u,v) for u,v,_ in X],
                                             [x for _,_,x in X])]).items()))
print('totals',len(out),dict(stats))
```
