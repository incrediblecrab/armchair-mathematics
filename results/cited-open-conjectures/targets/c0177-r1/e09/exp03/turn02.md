```python
import itertools
from hashlib import sha256
import networkx as nx
import numpy as np
from pysat.solvers import Solver

rad = (1, 1, 2, 3)
internal = [(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(6,8),(8,5)] + [(v,v+5) for v in range(5)]
O = nx.Graph(internal)
U = nx.Graph()
# Local sheet indices 0,1,2,3 stand for k-1,0,1,2.
for i in range(4):
    U.add_edges_from((10*i+x,10*i+y) for x,y in internal)
for i,j in [(0,1),(1,2),(2,3)]:
    U.add_edge(10*i+1,10*j)
for i,j in [(0,2),(1,3),(2,1)]:
    U.add_edge(10*i+6,10*j+9)

def boundary_types(G, ports):
    d = dict(nx.all_pairs_shortest_path_length(G))
    lit = lambda v,c: 4*v+c+1
    f = []
    for v in sorted(G):
        xs = [lit(v,c) for c in range(4)]
        f.append(xs)
        f.extend([-x,-y] for x,y in itertools.combinations(xs,2))
        for w,h in d[v].items():
            if w > v:
                f.extend([-lit(v,c),-lit(w,c)] for c in range(4) if h <= rad[c])
    # Each threshold variable is equivalent to seeing colour c within distance h.
    top = 4*len(G)
    flags = []
    for p in ports:
        for c,r in enumerate(rad):
            group = []
            for h in range(r):
                top += 1
                xs = [lit(v,c) for v in G if d[p][v] <= h]
                f.append([-top]+xs)
                f.extend([-x,top] for x in xs)
                group.append(top)
            flags.append(group)
    states = set()
    with Solver(name="g4",bootstrap_with=f) as S:
        while S.solve():
            m = set(S.get_model())
            vals = tuple(sum(z not in m for z in g) for g in flags)
            key = vals[:8],vals[8:]
            assert key not in states
            states.add(key)
            S.add_clause([-z if z in m else z for g in flags for z in g])
    print("order, joint/left/right type counts, port distances LL/RR/minLR:",
          len(G),len(states),len({l for l,r in states}),len({r for l,r in states}),
          d[ports[0]][ports[1]],d[ports[2]][ports[3]],
          min(d[l][r] for l in ports[:2] for r in ports[2:]),flush=True)
    return sorted(states)

op,up = (0,9,1,6),(0,9,31,36)
ot,ut = boundary_types(O,op),boundary_types(U,up)
def joined(a,b):
    r = np.array([y for x,y in a],dtype=np.int8)
    l = np.array([x for x,y in b],dtype=np.int8)
    return (r[:,None,:]+l[None,:,:] >= np.array(rad*2,dtype=np.int8)).all(axis=2)

M,OU,UO = joined(ot,ot),joined(ot,ut),joined(ut,ot)
for name,A in zip(("M","J_OU","J_UO"),(M,OU,UO)):
    print(name,A.shape,int(A.sum()),sha256(np.packbits(A,axis=None).tobytes()).hexdigest(),flush=True)
assert M.sum()==6036
def prod(a,b):
    return (a.astype(np.int32) @ b.astype(np.int32)) != 0
K = prod(OU,UO)
P = prod(M,M)
seen = {}
for e in range(2,101):
    code = P.tobytes()
    if code in seen:
        print("power repeat: M^%d = M^%d" % (e,seen[code]))
        break
    seen[code] = e
    print("exponent, M-power ones, positive diagonal entries of M^e J_OU J_UO:",
          e,int(P.sum()),int((P & K.T).any(axis=1).sum()),flush=True)
    P = prod(P,M)

words = "CACBADBAAB BABADACCBB BADACACBBA BCBDACBAAB AABDBBCCAA BCBDACBAAB ABACBDABBA".split()
def state(G,ports,word,types):
    d = dict(nx.all_pairs_shortest_path_length(G))
    assert all(d[v][w]>rad["ABCD".index(word[v])] for v,w in itertools.combinations(G,2) if word[v]==word[w])
    t = tuple(min([r]+[d[p][v] for v in G if word[v]=="ABCD"[c]])
              for p in ports for c,r in enumerate(rad))
    return types.index((t[:8],t[8:]))
u = state(U,up,"".join(words[i] for i in (6,0,1,2)),ut)
x,y,z = [state(O,op,words[i],ot) for i in (3,4,5)]
assert x==z and UO[u,x] and M[x,y] and M[y,x] and OU[x,u]
print("certified pump U->X->(Y->X)^n->U, sorted zero-based state indices U,X,Y:",u,x,y)
```
