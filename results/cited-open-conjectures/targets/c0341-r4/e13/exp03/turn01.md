```python
from collections import Counter, defaultdict, deque
from itertools import product
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

# Faces are oriented cyclically. The first four are exactly the eligible gluing faces.
def half(keep):
    outer, inner = [], []
    for i in range(2):
        t = 4 + 32*i
        a,b,y,c,d,z = range(t,t+6)
        tail = tuple(range(t+6,t+12))  # length-seven z--w path
        w,q,x,r = [(i+j)%4 for j in range(4)]
        orient = lambda f: f if i == 0 else f[::-1]
        outer.extend(map(orient, [
            (w,q,x,a,y,c,z)+tail,
            (x,r,w)+tail[::-1]+(z,d,y,b)
        ]))
        for j,(u,h,l,v) in enumerate([(x,a,b,y),(y,c,d,z)]):
            p = tuple(range(t+12+10*j,t+22+10*j))
            if 2*i+j in keep:
                inner.extend(map(orient, [(u,l)+p[::-1]+(h,), (v,h)+p+(l,)]))
            else:
                inner.append(orient((u,l,v,h)))
    return tuple(outer+inner)

def darts(f):
    return zip(f,f[1:]+f[:1])

def graph(F):
    return nx.Graph(e for f in F for e in darts(f))

H = half(range(4))
assert (len(graph(H)),graph(H).number_of_edges()) == (68,78)
assert [len(f) for f in H] == [13]*12

def glue(A,B,i,j,sgn,shift):
    c,d = A[i],B[j]
    rename = {v:c[(shift+sgn*h)%13] for h,v in enumerate(d)}
    return tuple(f for h,f in enumerate(A) if h!=i) + tuple(
        tuple(rename.get(v,68+v) for v in (f[::-1] if sgn==1 else f))
        for h,f in enumerate(B) if h!=j
    )

# Complete invariant of the sphere map up to reflection: root a dart, visit
# neighboring faces in boundary order, and number vertices at first occurrence.
def mapkey(F):
    deg = Counter(u for f in F for u in f)
    orientations = []
    bestroot = None
    for fs in (F,tuple(f[::-1] for f in F)):
        at = {(u,v):(h,j) for h,f in enumerate(fs) for j,(u,v) in enumerate(darts(f))}
        assert len(at)==sum(map(len,fs)) and all((v,u) in at for u,v in at)
        roots = []
        for h,f in enumerate(fs):
            if len(f)!=4: continue
            for j in range(4):
                sig = tuple(deg[f[(j+l)%4]] for l in range(4))
                roots.append((sig,h,j))
                if bestroot is None or sig<bestroot: bestroot=sig
        orientations.append((fs,at,roots))
    best = None
    for fs,at,roots in orientations:
        for sig,h,j in roots:
            if sig!=bestroot: continue
            seen={h}; queue=[(h,j)]; ids={}; code=bytearray()
            for g,k in queue:
                f=fs[g][k:]+fs[g][:k]
                code.append(len(f))
                for u,v in darts(f):
                    code.append(ids.setdefault(u,len(ids)))
                    g1,k1=at[v,u]
                    if g1 not in seen:
                        seen.add(g1); queue.append((g1,k1))
            assert len(seen)==len(fs)
            s=bytes(code)
            if best is None or s<best: best=s
    return best

reps={}
multiplicity=Counter()
B=half(())
for keep in range(4):  # copy exchange puts the unique retained chain in A
    A=half((keep,))
    for i,j,sgn,r in product(range(4),range(4),(-1,1),range(13)):
        F=glue(A,B,i,j,sgn,r)
        key=mapkey(F)
        reps.setdefault(key,((keep,i,j,sgn,r),F))
        multiplicity[key]+=1
print("seed gluings (retained copy first), sphere-map classes, orbit sizes:",
      sum(multiplicity.values()),len(reps),sorted(Counter(multiplicity.values()).items()),flush=True)

def oddg(G):
    D=nx.Graph()
    for u,v in G.edges:
        D.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
    return min((nx.single_source_shortest_path_length(D,(u,0)).get((u,1),10**6)
                for u in G if G.degree(u)),default=10**6)

def min_oct(G):
    vs=sorted(G); n=len(vs); ix={v:i+1 for i,v in enumerate(vs)}
    clauses=[]
    for u,v in G.edges:
        i,j=ix[u],ix[v]
        clauses.extend(([i,j,n+i,n+j],[i,j,-(n+i),-(n+j)]))
    for k in range(5):
        card=CardEnc.atmost(list(range(1,n+1)),bound=k,top_id=2*n)
        with Solver(name='g3',bootstrap_with=clauses+card.clauses) as s:
            if s.solve():
                pos=set(s.get_model())
                Z=[v for v in vs if ix[v] in pos]
                R=G.copy(); R.remove_nodes_from(Z)
                assert len(Z)<=k and nx.is_bipartite(R)
                I=[]
                for U in nx.connected_components(R):
                    col=nx.bipartite.color(R.subgraph(U))
                    parts=[[v for v in U if col[v]==b] for b in (0,1)]
                    I.extend(max(parts,key=len))
                assert len(I)>=25 and not G.subgraph(I).number_of_edges()
                return Z,sorted(I)
    raise AssertionError("no four-vertex transversal")

hist=Counter()
example=None
for spec,F in reps.values():
    G=graph(F)
    assert (len(G),G.number_of_edges(),len(F))==(53,66,15)
    assert nx.check_planarity(G)[0] and nx.number_of_selfloops(G)==0
    assert Counter(map(len,F))=={4:7,13:8}
    og=oddg(G)
    assert og==13
    Z,I=min_oct(G)
    hist[og,len(Z)]+=1
    if example is None: example=(spec,Z,I[:25])
print("seed (odd girth, exact minimum vertex transversal) histogram:",sorted(hist.items()))
print("first seed: (retained chain, face A, face B, sign, offset), transversal, independent 25-set:",example)

# Exhaustive depth-four exclusion test in a relaxation of the flip search.
# Replacing a shared path by an equal-length path in the merged face preserves
# the sum of the two perimeters. Allow EVERY such split, even unrealizable ones.
def allowed(n):
    return n>=4 and (n%2==0 or n>=13)
layer={(4,)*7+(13,)*8}
for depth in range(5):
    print("depth, distinct relaxed perimeter profiles, min facial squares:",
          depth,len(layer),min(p.count(4) for p in layer))
    assert all(4 in p for p in layer)
    if depth==4: break
    nxt=set()
    for p in layer:
        for a,b in {(p[i],p[j]) for i in range(15) for j in range(i+1,15)}:
            rest=list(p); rest.remove(a); rest.remove(b)
            for x in range(4,(a+b)//2+1):
                y=a+b-x
                if allowed(x) and allowed(y):
                    nxt.add(tuple(sorted(rest+[x,y])))
    layer=nxt

# If neither diagonal of a facial square folds safely, both opposite pairs
# have an odd path of length exactly 11. The two paths cross in the exterior
# disk. At a shared vertex split their lengths as i+(11-i), j+(11-j).
# Closing at an edge of the square yields these four closed-walk lengths.
bad=[]
shortest=Counter()
for i,j in product(range(12),repeat=2):
    closed=(1+i+j,1+(11-i)+(11-j),1+i+(11-j),1+(11-i)+j)
    q=min(z for z in closed if z%2)
    shortest[q]+=1
    if q>=13: bad.append((i,j))
print("crossing split pairs, pairs avoiding a short odd closed walk, largest forced bound:",
      sum(shortest.values()),len(bad),max(shortest))
assert not bad

# A safe square fold removes at least two edges. Lemma 1 on the folded
# graph gives a cover this small. Choose an endpoint of each cover edge
# OTHER than the merged vertex; the resulting transversal lifts one-to-one.
budget=(66-2)//13
print("four-flip family: lifted transversal upper bound, independent-set lower bound:",
      budget,(53-budget+1)//2)
```
