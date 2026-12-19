```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque
from math import gcd
import networkx as nx

# P=(b Delta_3)*(2 Delta_2), independent join grades, b=2,3.
# g cyclically shifts each set of barycentric coordinates one position.
# At b=3 neither a minimum interior face nor its one-vertex extension
# can be globally fixed: test cyclic components without that certificate.
def run(b, cap=150):
    def alcoves(n,b):
        pts=[p for p in product(range(b+1),repeat=n) if sum(p)==b]
        index={p:i for i,p in enumerate(pts)}
        fs=set()
        for start in product(range(b),repeat=n-1):
            for perm in permutations(range(n-1)):
                x=list(start); path=[tuple(x)]
                for j in perm:
                    x[j]+=1; path.append(tuple(x))
                if all(all(a<=c for a,c in zip(x,x[1:])) for x in path):
                    fs.add(tuple(sorted(index[tuple(v-u for u,v in
                        zip((0,)+x,x+(b,)))] for x in path)))
        assert len(fs)==b**(n-1)
        return pts,frozenset(fs)
    A,start=alcoves(4,b); B,bt=alcoves(3,2)
    na=len(A)
    rot=tuple(A.index(p[-1:]+p[:-1]) for p in A)+tuple(
        na+B.index(p[-1:]+p[:-1]) for p in B)
    powers=[tuple(range(len(rot)))]
    for _ in range(12): powers.append(tuple(rot[i] for i in powers[-1]))
    def move(f,e): return tuple(sorted(powers[e][i] for i in f))
    assert {move(f,1) for f in start}==start
    # Enumerate invariant flips of empty parallelograms. Replace the two
    # old triangles joined to their common link; each replacement has
    # the same support, boundary, and unit tetrahedron volumes.
    diags=defaultdict(list)
    for i,j in combinations(range(na),2):
        diags[tuple(u+v for u,v in zip(A[i],A[j]))].append((i,j))
    directions=set()
    for ds in diags.values():
        for p,q in permutations(ds,2):
            orb=tuple(sorted({(move(p,e),move(q,e)) for e in range(4)}))
            directions.add(orb)
    def neighbors(fs):
        edge={p for f in fs for p in combinations(f,2)}
        for orb in sorted(directions):
            if not all(p in edge and q not in edge for p,q in orb): continue
            cur=set(fs)
            for p,q in orb:
                old=[f for f in cur if set(p)<=set(f)]
                if not old or not all(len(set(q)&set(f))==1 for f in old): break
                links=[{next(iter(set(f)-set(p)-set(q))) for f in old if v in f}
                       for v in q]
                if not links[0] or links[0]!=links[1]: break
                if any(set(q)<=set(f) for f in cur): break
                cur.difference_update(old)
                cur.update(tuple(sorted(q+(v,z))) for v in p for z in links[0])
            else:
                nxt=frozenset(cur)
                if {move(f,1) for f in nxt}==cur:
                    assert len(nxt)==len(fs)
                    yield nxt
    # Interior fixed-point counts independently of every triangulation.
    def posfixed(n,total,e):
        c=gcd(n,e); q=n//c
        from math import comb
        return comb(total//q-1,c-1) if total%q==0 and total//q>=c else 0
    def I(j,e):
        return sum(posfixed(4,b*i,e)*posfixed(3,2*(j-i),e) for i in range(1,j))
    def trV(e): return 4*int(e%4==0)+3*int(e%3==0)
    h=[I(5,e)-trV(e)*I(4,e) for e in range(12)]
    assert not I(3,0) and I(4,0)>1
    def intfaces(fs,pts,j,offset):
        return {tuple(v+offset for v in z) for f in fs for z in combinations(f,j)
                if all(any(pts[v][i] for v in z) for i in range(len(pts[0])))}
    B2=intfaces(bt,B,2,na); B3=intfaces(bt,B,3,na)
    assert not intfaces(bt,B,1,na)
    from functools import lru_cache
    @lru_cache(None)
    def key(f): return min(move(f,e) for e in range(12))
    @lru_cache(None)
    def stab(f): return tuple(e for e in range(12) if move(f,e)==f)
    def analyze(fs):
        A2=intfaces(fs,A,2,0); A3=intfaces(fs,A,3,0)
        assert not intfaces(fs,A,1,0)
        mins={a+c for a in A2 for c in B2}
        co={a+c for a in A2 for c in B3}|{a+c for a in A3 for c in B2}
        left={key(x) for x in mins}; right={key(y) for y in co}
        G=nx.MultiGraph(); G.add_nodes_from(left|right)
        for y in right:
            flags={min(move(x,e) for e in stab(y)) for x in combinations(y,4) if x in mins}
            for x in flags: G.add_edge(key(x),y)
        cost={}
        for x in left:
            n=sum(trV(e)-sum(powers[e][v]==v for v in x) for e in stab(x))
            assert n%len(stab(x))==0
            cost[x]=n//len(stab(x))
            assert 0<=cost[x]<G.degree(x)
        rows=[]
        for cc in nx.connected_components(G):
            L=cc&left; R=cc&right
            beta=G.subgraph(cc).number_of_edges()-len(cc)+1
            trivial=len(R)-sum(cost[x] for x in L)
            dim=sum(12//len(stab(y)) for y in R)-3*sum(12//len(stab(x)) for x in L)
            rows.append((beta,dim,trivial))
        assert len(mins)==I(4,0)
        assert sum(x[1] for x in rows)==h[0]
        assert sum(x[2] for x in rows)*12==sum(h)
        return tuple(sorted(rows)),(sum(len(stab(x))==12 for x in left),
                                    sum(len(stab(x))==12 for x in right))
    seen={start}; queue=deque([start]); stats=Counter(); fixed=Counter()
    while queue and sum(stats.values())<cap:
        fs=queue.popleft()
        sig,fx=analyze(fs)
        stats[sig]+=1; fixed[fx]+=1
        for ns in neighbors(fs):
            if ns not in seen: seen.add(ns); queue.append(ns)
    print("b",b,"triangulations analyzed",sum(stats.values()),"flip queue remaining",len(queue),
          "normalized volume",len(start)*len(bt),"I4,I5",I(4,0),I(5,0))
    print("order 1,2,3,4,6,12 traces",[h[e] for e in (0,6,4,3,2,1)],
          "trivial",sum(h)//12,"fixed (min,coface) histogram",sorted(fixed.items()))
    print("component signatures (cycle rank, ordinary dimension, trivial multiplicity):")
    for sig,n in sorted(stats.items()): print(n,sig)
for b in (2,3): run(b)
```
