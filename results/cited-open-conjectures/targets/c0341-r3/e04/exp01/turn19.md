```python
from array import array
from functools import lru_cache
from itertools import combinations, permutations
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Test arbitrary subdivisions of an unbounded planar core family. Start
# with a triangle of active vertices. Stack a tetrahedron on the active
# face and choose any of its three new faces as the next active face.
# Keep or omit each core edge and give every kept edge any positive path
# length. Even multiple internally disjoint paths per active pair are
# allowed. All are planar: draw parallel paths in a tube about a core edge.
#
# Two primitives suffice: add a private path between active vertices, or
# replace one active vertex by a new one, optionally joining the two by a
# private path. The other new edges can be supplied on the next active face.
# A path > g+1 can be shortened by two, preserving all parity and girth
# constraints, decreasing W by two and A by one, and IMPROVING the score.
pairs = tuple(combinations(range(3), 2))
perms = tuple(permutations(range(3)))
pair_perms = [tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs)
              for p in perms]
mask_perms = [tuple(sum(1<<p[j] for j in range(3) if s & (1<<j)) for s in range(8))
              for p in perms]
deadline = monotonic()+265

def run(k):
    g,M = 2*k+3,2*k+1
    # t[S] = alpha with only S allowed on the active face, minus f(empty).
    # D stores shortest even/odd active-to-active walk lengths capped at g.
    # The unnormalized score carried at each state is kW-M*f(empty).
    ops = [(0,i,j,L) for i,j in pairs for L in range(1,g+2)]
    ops += [(1,i,i,L) for i in range(3) for L in range(g+2)]  # L=0: absent

    @lru_cache(None)
    def canonD(D):
        images = [tuple(D[q] for q in p) for p in pair_perms]
        z = min(images)
        return z,tuple(i for i,s in enumerate(images) if s==z)

    @lru_cache(None)
    def canonT(t,ps):
        return min((tuple(t[q] for q in mask_perms[p]),p) for p in ps)

    @lru_cache(None)
    def dmoves(D):
        mat = [[(0,g) for _ in range(3)] for _ in range(3)]
        for (u,v),z in zip(pairs,D):
            mat[u][v] = mat[v][u] = z
        out = []
        for j,(kind,u,v,L) in enumerate(ops):
            if kind==0 and L+mat[u][v][1-(L%2)]<g:
                continue
            ds = []
            for x,y in pairs:
                if kind:
                    if u not in (x,y):
                        ds.append(mat[x][y])
                    elif L==0:
                        ds.append((g,g))
                    else:
                        q = mat[x][y]
                        ds.append((min(g,L+q[L%2]),min(g,L+q[1-L%2])))
                else:
                    # Any new shortest walk of length < g can use the new
                    # private path at most once after deleting closed subwalks.
                    e,o = mat[x][y]
                    for s,h in ((u,v),(v,u)):
                        a,b = mat[x][s]
                        c,d = mat[h][y]
                        p,q = L+min(a+c,b+d),L+min(a+d,b+c)
                        if L%2:
                            p,q = q,p
                        e,o = min(e,p),min(o,q)
                    ds.append((e,o))
            dest,ps = canonD(tuple(ds))
            out.append((j,dest,ps))
        return out

    @lru_cache(None)
    def tmoves(t):
        result = []
        for kind,u,v,L in ops:
            # For marked-selected endpoints, the optimal number of internal
            # path vertices is floor((L-number_marked)/2). Marking both ends
            # of a unit edge is forbidden. Old f permits subsets of a mark:
            # using fewer endpoints can only free additional path vertices.
            val = []
            if kind==0:
                ends = (1<<u)|(1<<v)
                for S in range(8):
                    q = S & ends
                    w = -100
                    while True:
                        count = q.bit_count()
                        if L!=1 or count!=2:
                            w = max(w,t[(S & ~ends)|q]+(L-count)//2)
                        if not q:
                            break
                        q = (q-1)&S&ends
                    val.append(w)
                new_vertices = L-1
            else:
                bit = 1<<u
                for S in range(8):
                    w = -100
                    for old in (0,1):
                        for new in range(1+bool(S & bit)):
                            if L==1 and old and new:
                                continue
                            z = t[(S & ~bit)|(old<<u)]+new
                            w = max(w,z+((L-old-new)//2 if L else 0))
                    val.append(w)
                new_vertices = max(1,L)
            assert all(0<=v-val[0]<=s.bit_count() for s,v in enumerate(val))
            result.append((tuple(v-val[0] for v in val),k*new_vertices-M*val[0]))
        return result

    start = (((g,g),)*3,tuple(s.bit_count() for s in range(8)))
    states,ids = [start],{start:0}
    src,dst,inc,how = array("i"),array("i"),array("i"),array("H")
    for i,(D,t) in enumerate(states):
        row = {}
        tt = tmoves(t)
        for op,nd,ps in dmoves(D):
            nt,w = tt[op]
            nt,p = canonT(nt,ps)
            key = nd,nt
            j = ids.get(key)
            if j is None:
                j = len(states)
                states.append(key)
                ids[key] = j
            if j not in row or row[j][0]<w:
                row[j] = w,6*op+p
        for j,(w,h) in row.items():
            src.append(i)
            dst.append(j)
            inc.append(w)
            how.append(h)
        if i%1024==0 and (monotonic()>deadline or len(src)>4500000):
            print("k",k,"incomplete transition enumeration: processed",i,
                  "states discovered",len(states),"arcs",len(src),flush=True)
            return False
    a,b,w = [np.frombuffer(z,dtype=np.int32) for z in (src,dst,inc)]
    price = np.array([M*t[7] for D,t in states],dtype=np.int32)
    neg = -100000000
    best = np.full(len(states),neg,np.int32)
    best[0] = 3*k
    hist = [best]
    while True:
        nxt = best.copy()
        q = best[a]
        np.maximum.at(nxt,b,np.where(q==neg,neg,q+w))
        if np.array_equal(nxt,best):
            assert best[0]>=3*k and np.all(best>neg) and np.all(best[b]>=best[a]+w)
            fixed = True
            break
        best = nxt
        hist.append(best)
        if int((best-price).max())>0:
            fixed = False
            break
        if monotonic()>deadline or len(hist)*best.nbytes>180000000:
            print("k",k,"complete states",len(states),"arcs",len(a),
                  "incomplete score relaxation after",len(hist)-1,"rounds",flush=True)
            return False
    margin = int((best-price).max())
    print("k",k,"reachable signatures",len(states),"undominated transition arcs",len(a),
          "relaxation rounds",len(hist)-1,"Bellman upper certificate",fixed,
          "maximum score" if fixed else "positive score",margin,flush=True)
    # C_g belongs to the family: use paths of lengths 1,1,g-2 on the
    # initial triangle. It has score -1, so a fixed point at -1 is sharp.
    assert margin>=-1
    if margin>=0:
        i = int(np.argmax(best-price))
        trace = []
        for r in range(len(hist)-1,0,-1):
            if hist[r-1][i]==hist[r][i]:
                continue
            hits = np.flatnonzero((b==i)&(hist[r-1][a]+w==hist[r][i]))
            assert len(hits)
            e = int(hits[0])
            trace.append(divmod(how[e],6))
            i = int(a[e])
        assert i==0
        H = nx.empty_graph(3)
        face = [0,1,2]
        for op,p in reversed(trace):
            kind,i,j,L = ops[op]
            u = face[i]
            if kind:
                v = len(H)
                H.add_node(v)
                face[i] = v
            else:
                v = face[j]
            if L:
                path = [u]+list(range(len(H),len(H)+L-1))+[v]
                H.add_edges_from(zip(path,path[1:]))
            face = [face[h] for h in perms[p]]
        W = len(H)
        A,rem = divmod(k*W-margin,M)
        assert not rem and nx.check_planarity(H)[0]
        lift = nx.Graph()
        lift.add_nodes_from((v,h) for v in H for h in (0,1))
        for u,v in H.edges():
            lift.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
        og = min((ds[(v,1)] for v in H if (v,1) in
                  (ds:=nx.single_source_shortest_path_length(lift,(v,0)))),default=None)
        assert og is not None and og>=g
        for sz in (A,A+1):
            enc = CardEnc.atleast(lits=list(range(1,W+1)),bound=sz,top_id=W,
                                  encoding=EncType.seqcounter)
            with Solver(name='g4',bootstrap_with=enc.clauses+
                        [[-u-1,-v-1] for u,v in H.edges()]) as solver:
                assert solver.solve()==(sz==A)
        print("reconstructed k,W,A,odd girth,margin",k,W,A,og,margin,
              "edge list",sorted(tuple(sorted(e)) for e in H.edges()),flush=True)
    for f in (canonD,canonT,dmoves,tmoves):
        f.cache_clear()
    return True

for k in (2,3,4,5,6,7,9):
    if monotonic()>deadline or not run(k):
        break
```
