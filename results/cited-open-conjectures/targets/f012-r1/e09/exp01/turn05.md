```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import networkx as nx

# Stress the case not covered by a globally fixed minimum face:
# g exchanges two hexagons with a twist and reverses an odd-length segment.
# Use independent join grades. Every simplex is unimodular (only the zero box).
rim = ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))
def D(p): return (p[0]-p[1],p[0])
def norm(p): return max(abs(p[0]),abs(p[1]),abs(p[0]-p[1]))

def test(k,c):
    length=2*c+1
    H={p for p in product(range(-k,k+1),repeat=2) if norm(p)<=k}
    tri=set()
    for x,y in H:
        for i,(u,v) in enumerate(rim):
            a,b=rim[(i+1)%6]
            f=((x,y),(x+u,y+v),(x+a,y+b))
            if all(p in H for p in f):
                assert abs(u*b-a*v)==1
                tri.add(tuple(sorted(f)))
    assert len(tri)==6*k*k
    edges=Counter(z for f in tri for z in combinations(f,2))
    hv={p for p in H if norm(p)<k}
    he={z for z,m in edges.items() if m==2}
    assert {p for z,m in edges.items() if m==1 for p in z}==H-hv
    pts=sorted(H); lookup={p:i for i,p in enumerate(pts)}
    n=len(pts); off=2*n
    perm=tuple(range(n,2*n))+tuple(lookup[D(p)] for p in pts)+tuple(
        off+length-j for j in range(length+1))
    pw=[tuple(range(len(perm)))]
    for _ in range(12): pw.append(tuple(perm[i] for i in pw[-1]))
    assert len(set(pw[:12]))==12 and pw[12]==pw[0]
    def mv(f,e): return tuple(sorted(pw[e][v] for v in f))
    facets={tuple(lookup[p] for p in f)+tuple(n+lookup[p] for p in h)+(off+j,off+j+1)
            for f in tri for h in tri for j in range(length)}
    assert len(facets)==(6*k*k)**2*length and {mv(f,1) for f in facets}==facets

    V1={(lookup[p],) for p in hv}; E1={tuple(lookup[p] for p in z) for z in he}
    V2={(n+i,) for i, in V1}; E2={(n+i,n+j) for i,j in E1}
    S1={(off+j,) for j in range(1,length)}; S2={(off+j,off+j+1) for j in range(length)}
    def join(*factors): return {sum(z,()) for z in product(*factors)}
    L=join(V1,V2,S1)
    R=join(E1,V2,S1)|join(V1,E2,S1)|join(V1,V2,S2)
    @lru_cache(None)
    def stab(f): return tuple(e for e in range(12) if mv(f,e)==f)
    @lru_cache(None)
    def rep(f): return min(mv(f,e) for e in range(12))
    left={rep(x) for x in L}; right={rep(y) for y in R}
    graph=nx.MultiGraph(); graph.add_nodes_from(left|right)
    for y in right:
        for x in {min(mv(x,e) for e in stab(y)) for x in combinations(y,3) if x in L}:
            graph.add_edge(rep(x),y)
    def trV(e):
        return 0 if e%2 else 4+2*(2,1,-1,-2,-1,1)[(e//2)%6]
    def tq(x,e): return trV(e)-sum(pw[e][v]==v for v in x)
    cost={}
    for x in left:
        st=stab(x); t=sum(tq(x,e) for e in st)
        assert t%len(st)==0
        cost[x]=t//len(st)
        assert 0<=cost[x]<graph.degree(x)
    components=[]
    for cc in nx.connected_components(graph):
        l=cc&left; rr=cc&right
        beta=graph.subgraph(cc).number_of_edges()-len(cc)+1
        ordinary=sum(12//len(stab(y)) for y in rr)-5*sum(12//len(stab(x)) for x in l)
        components.append((beta,ordinary,len(rr)-sum(cost[x] for x in l)))
    # Independent grade-r and grade-(r+1) interior counts, including the
    # exchange of the two hexagon grades at odd powers of the generator.
    def hexint(j,u):
        return 1+3*k*j*(k*j-1) if u%6==0 else 1
    def I(j,e):
        ans=0
        for a in range(1,j-1):
            for b in range(1,j-a):
                z=j-a-b
                if e%2:
                    ans+=(a==b and z%2==0)*hexint(a,e)
                else:
                    ans+=hexint(a,e//2)*hexint(b,e//2)*(length*z-1)
        return ans
    h=[I(4,e)-trV(e)*I(3,e) for e in range(12)]
    hg=[sum(mv(y,e)==y for y in R)-sum(tq(x,e) for x in L if mv(x,e)==x)
        for e in range(12)]
    assert h==hg and len(L)==I(3,0)
    assert sum(h)==12*sum(row[2] for row in components)
    assert h[0]==sum(row[1] for row in components)
    assert not any(1 in stab(x) for x in left)
    assert h[2]==1-4*c<0 and h[1]==1 and h[3]==1
    # For <g^2> a fixed minimum face DOES exist. Its complete-link
    # penultimate invariant count is the ray-orbit count minus fixed rank.
    local=[]
    for x in L:
        if mv(x,2)!=x: continue
        rays={v for y in R if set(x)<=set(y) for v in set(y)-set(x)}
        orbits={min(pw[e][v] for e in range(0,12,2)) for v in rays}
        nfix=sum(tq(x,e) for e in range(0,12,2))
        assert nfix%6==0
        local.append(len(orbits)-nfix//6)
    assert local and 0<max(local)<=sum(h[::2])//6
    print("k,c",k,c,"facets",len(facets),"I3,I4",I(3,0),I(4,0),
          "order traces",tuple(h[e] for e in (0,6,4,3,2,1)),
          "C6,C12 multiplicities",(sum(h[::2])//6,sum(h)//12),
          "C6 local bounds histogram",sorted(Counter(local).items()))
    print(" components (cycle rank,dim,trivial):",sorted(components))
for k,c in ((1,1),(1,2),(1,4),(2,1),(2,2)):
    test(k,c)
```
