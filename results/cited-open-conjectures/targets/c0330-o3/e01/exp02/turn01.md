```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np

# m=5: a copy uses all vertices but one. Its complement on those
# vertices must fit inside a P4 (the complement of P4 is another P4).
def edge(a,b):
    return tuple(sorted((a,b)))

def fits(E):
    deg = Counter(v for e in E for v in e)
    return (len(E) <= 3 and len(deg) <= 4 and max(deg.values(),default=0) <= 2
            and not (len(E) == 3 and len(deg) == 3))

def copy5(E):
    return fits(E) or any(fits([e for e in E if v not in e])
                          for v in {u for e in E for u in e})

def test5():
    # Fix one complement edge e and a witness after deleting e.
    # Label the omitted vertex 0, the allowed residual path 1-2-3-4.
    # Endpoints of e outside that path may use labels 5,6.
    # Every nonisolated vertex has degree <=4: in a witness for deleting
    # one of its incident edges it is retained, with <=2 retained neighbors.
    # At most four fresh neighbors of 0 are needed; fresh labels are symmetric.
    P = [(1,2),(2,3),(3,4)]
    counts = Counter()
    best = -1
    for mask in range(8):
        F = {p for j,p in enumerate(P) if mask>>j&1}
        for e in combinations(range(1,7),2):
            if e in F: continue
            R = F | {e}
            used = sorted({v for f in R for v in f})
            for k in range(min(4,len(used))+1):
                for nb in combinations(used,k):
                    for new in range(5-k):
                        E = R | {(0,v) for v in (*nb,*range(7,7+new))}
                        if max(Counter(v for f in E for v in f).values())>4: continue
                        if copy5(E): continue
                        if all(copy5(E-{f}) for f in E):
                            counts[len(E)] += 1
                            best = max(best,len(E))
    print("m=5 all s (complement isolates freely padded): max complement size",
          best,"strict threshold 7; generating descriptions, not iso counts:",sorted(counts.items()))

test5()

# Fully joined matching, t>=1: compute rigorous preliminary parameter
# bounds using the common s-clique necessary for EVERY missing edge.
# d[i] counts clique vertices missed by exceptional i. A,B are the two
# exceptional-neighbor masks for a single matching pair.
for h in (5,3):
    allmask = (1<<h)-1
    typ = list(combinations(range(1<<h),2))+[(a,a) for a in range(1<<h)]
    typ.sort(key=lambda ab:sum(v.bit_count() for v in ab))
    price = np.array([a.bit_count()+b.bit_count() for a,b in typ],dtype=np.int16)
    out = Counter()
    ex = {}
    for g in nx.graph_atlas_g():
        if len(g)!=h: continue
        q = g.number_of_edges()
        N = [sum(1<<j for j in g[i]) for i in range(h)]
        omega = [0]*(1<<h)
        for mask in range(1,1<<h):
            i=(mask&-mask).bit_length()-1
            omega[mask]=max(omega[mask^(1<<i)],1+omega[mask&N[i]])
        def cap(a,b,i):
            if a>>i&1: return 100
            return max(omega[a&N[i]], (1+omega[a&b&N[i]]) if b>>i&1 else 0)
        caps = np.array([[min(cap(a,b,i),cap(b,a,i)) for i in range(h)]
                         for a,b in typ],dtype=np.int16)
        # Necessary common-clique bound for a missing exceptional-exceptional edge.
        non = [(i,j,2+omega[N[i]&N[j]]) for i,j in combinations(range(h),2) if not g.has_edge(i,j)]
        rows = [d for d in product(*(range(3+omega[N[i]]) for i in range(h)))
                if sum(d)>=4 and all(max(d[i],d[j])<=v for i,j,v in non)]
        for p in range(0,len(rows),160):
            ds=np.array(rows[p:p+160],dtype=np.int16)
            ok=(caps[None,:,:]>=ds[:,None,:]).all(axis=2)
            cheapest=price[ok.argmax(axis=1)]
            for d,c in zip(ds.tolist(),cheapest.tolist()):
                D=sum(d)
                budget=D+(h+1)//2-q
                assert c>=1
                T=budget//c
                if T<1: continue
                out[T]+=1
                if T not in ex: ex[T]=(list(g.edges()),d,c,budget)
    print("h",h,"fully joined, s>=4 with no universal clique vertex:",
          "upper-bound-on-t histogram over relaxed profiles",sorted(out.items()),
          "largest-bound profile",ex[max(out)])
```
