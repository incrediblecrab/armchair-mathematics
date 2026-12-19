```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
import base64, zlib
import networkx as nx
from pysat.solvers import Solver

archive = 'c-qaE!ES>v42JK0DJRP+SbNBFsCrB%CiT!mH}(CcC9xAife}hVi$n{KaX$Pz1}<l=evSZpIDy$};8!?61;EXj`4iUWPe7S{YxW(`#>_5_kMkgtbu=-o@k%b%D;fkH9m^2NULoBOT+w*kT!^p2Yr1^<9v{EwvsM8WKq8-*;=@=i->ET<2OEh=a#CghW4pN-g!vWCyz_D0kI;ngW@PQG+@<!-84fbK2aH|$u<a1XLq3qddwqp9N_b^`ss40FU$w5j3+oS(`KrLjW5<`_>*uc?<CEUF{`!SjUp<yT-tsYAzqgU~`|d7%;`+_eU%>O#Lwt2vzKQ&C%wM}A*Un!_edQ1z>(t-E{`b`Wl9jJOe<|?%nB8BB_h;HZD;ML{pC8cISM>GucaW(+zjFT@;;SM)Mi(!B|0}hA3)WwO{xZA%M&F-PzK=KyvpIbo#JMFvuckdlB)lDhP}mZWXuCyXZ$WG>-%v{v@uQPJ3W9P_S?n+?JWLQ4L*pmom_I>x0sJ>gD-!$f038MtrHTq~>xHpV7V(9LZKL~qDi`0W(Q==ckN?BRrue?@^QY(K4<6Om4TpM7*H<sDKat31sF-(4=6laje~stkp~SM)-{bnuTpz3J8~8*b-$VLl;0yVKDL#6_>twz^JaZ7w'
parents = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(archive)).splitlines()]
assert len(parents) == 31

def edge(u, v):
    return min(u,v), max(u,v)

def edges(G):
    return sorted(edge(u,v) for u,v in G.edges())

def four_cuts(G):
    M = dict.fromkeys(edges(G), 0)
    for k,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            M[edge(u,v)] |= 1 << k
    pairs = defaultdict(list)
    for e,f in combinations(M,2):
        pairs[M[e]^M[f]].append((e,f))
    for group in pairs.values():
        for (e,f),(g,h) in combinations(group,2):
            if f >= g:
                continue
            cut = e,f,g,h
            H = G.copy()
            H.remove_edges_from(cut)
            sides = list(nx.connected_components(H))
            if len(sides) != 2 or not all(H.subgraph(S).number_of_edges() >= len(S) for S in sides):
                continue
            if not all((u in sides[0]) != (v in sides[0]) for u,v in cut):
                continue
            assert len(set(e+f+g+h)) == 8
            yield sorted(tuple(sorted(S)) for S in sides)

frags, ports, origin = [], [], []
buckets = defaultdict(list)
ncut = 0
for i,G in enumerate(parents):
    assert len(G) == 44 and nx.is_connected(G) and all(d==3 for _,d in G.degree())
    for sides in four_cuts(G):
        ncut += 1
        for S in sides:
            F = nx.relabel_nodes(G.subgraph(S),dict(zip(S,range(len(S)))),copy=True)
            key = tuple(sorted(tuple(sorted(Counter(ds.values()).items()))
                               for _,ds in nx.all_pairs_shortest_path_length(F)))
            if any(nx.is_isomorphic(F,frags[id_]) for id_ in buckets[key]):
                continue
            P = tuple(sorted(v for v,d in F.degree() if d==2))
            assert len(P)==4 and all(d in (2,3) for _,d in F.degree())
            buckets[key].append(len(frags))
            frags.append(F)
            ports.append(P)
            origin.append((i,S))
orders = Counter(map(len,frags))
print('Parents, cyclic four-cuts, nonisomorphic fragments:',len(parents),ncut,len(frags),
      'orders:',sorted(orders.items()),flush=True)
assert (ncut,len(frags),orders[8]) == (238,156,1)

def check(G, color):
    assert set(color) == set(edges(G)) and all(c in range(6) for c in color.values())
    for c in range(6):
        M = {e for e,k in color.items() if k==c}
        V = {v for e in M for v in e}
        assert len(V) == 2*len(M)
        if c>=2:
            assert set(edges(G.subgraph(V))) == M

def encode(G, E):
    clauses = []
    for i,e in enumerate(E):
        row = list(range(6*i+1,6*i+7))
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
        for j,f in enumerate(E[:i]):
            if set(e)&set(f):
                cs = range(6)
            elif any(G.has_edge(u,v) for u in e for v in f):
                cs = range(2,6)
            else:
                continue
            clauses.extend([-(6*i+c+1),-(6*j+c+1)] for c in cs)
    return clauses

# Keep one independently validated, exact state per directional split if it
# exists. Completeness of this subrelation is unnecessary for a positive proof.
W = {}
boundary = {}
miss = []
hist = Counter()
swap = (0,1,4,5,2,3)
for fid,(F,P) in enumerate(zip(frags,ports)):
    n = len(F)
    H = F.copy()
    H.add_edges_from((v,n+i) for i,v in enumerate(P))
    E = edges(H)
    good = 0
    with Solver(name='g4',bootstrap_with=encode(H,E)) as s:
        for q in P[1:]:
            L = frozenset((P[0],q))
            units = []
            for t,(u,v) in enumerate(E):
                if v>=n:
                    units.append(6*t+1)
                else:
                    for w in set((u,v))&set(P):
                        units.extend(-(6*t+c+1) for c in ((2,3) if w in L else (4,5)))
            if not s.solve(assumptions=units):
                miss.append((fid,origin[fid],sorted(L)))
                continue
            good += 1
            pos = {k for k in s.get_model() if k>0}
            rows = [[c for c in range(6) if 6*t+c+1 in pos] for t in range(len(E))]
            assert all(len(r)==1 for r in rows)
            C = {e:r[0] for e,r in zip(E,rows)}
            for side,col in ((L,C),(frozenset(P)-L,{e:swap[c] for e,c in C.items()})):
                check(H,col)
                W[fid,side] = {e:col[e] for e in edges(F)}
                state = {}
                for j,v in enumerate(P):
                    strong = frozenset(col[edge(v,w)] for w in F[v] if col[edge(v,w)]>=2)
                    pendant = col[v,n+j]
                    assert pendant == 0 and strong <= ({4,5} if v in side else {2,3})
                    state[v] = (pendant,strong)
                boundary[fid,side] = state
    hist[n,good] += 1
print('(order, realized splits out of 3) -> fragments:',sorted(hist.items()),flush=True)
print('Successful split tests:',len(W)//2,'of',3*len(frags),'misses:',miss,flush=True)

# Compose on ordered pairs of ports. Every two-port signature below actually
# occurs in a stored coloring; swap order too, so both join bijections count.
ins, outs = set(), set()
for (fid,L),state in boundary.items():
    R = set(ports[fid])-L
    ins.update(tuple(state[v] for v in p) for p in permutations(L))
    outs.update(tuple(state[v] for v in p) for p in permutations(R))
def joins(a,b):
    return all(c==d and S.isdisjoint(T) for (c,S),(d,T) in zip(a,b))
compatible = sum(joins(a,b) for a,b in product(outs,ins))
print('Distinct outgoing/incoming two-port signatures:',len(outs),len(ins),
      'compatible ordered pairs:',compatible,'of',len(outs)*len(ins))
assert compatible == len(outs)*len(ins)

def glued_ring(ids,frames):
    G = nx.Graph()
    offsets = []
    n = 0
    for i in ids:
        offsets.append(n)
        G.add_edges_from((n+u,n+v) for u,v in frags[i].edges())
        n += len(frags[i])
    for k,p in enumerate(frames):
        j = (k+1)%len(ids)
        assert sorted(p) == list(ports[ids[k]])
        for t in (0,1):
            G.add_edge(offsets[k]+p[2+t],offsets[j]+frames[j][t])
    assert len(G)==n and all(d==3 for _,d in G.degree())
    return G,offsets

X = next(i for i,F in enumerate(frags) if len(F)==8)
assert ports[X] == (0,2,3,4)
f,g,h = (0,2,3,4),(0,2,4,3),(0,4,2,3)
reps = [glued_ring([X]*3,frames)[0] for frames in ((f,f,f),(f,f,g),(f,f,h),(f,h,h),(h,h,h))]
print('Isomorphic pairs among the five unmarked triangle representatives:',
      [(i,j) for i,j in combinations(range(5),2) if nx.is_isomorphic(reps[i],reps[j])])
print('X internal edges:',edges(frags[X]))
for q in ports[X][1:]:
    L = frozenset((ports[X][0],q))
    if (X,L) in W:
        print('X left:',sorted(L),'lex-edge digits:',''.join(str(W[X,L][e]) for e in edges(frags[X])),
              'port states:',[(c,sorted(S)) for c,S in (boundary[X,L][v] for v in ports[X])])

if not miss:
    # Indexed cyclic positions, each with six choices of left pair and two
    # outgoing twists. These are construction counts, not isomorphism counts.
    total = withX = small = smallX = 0
    for a,b,c in product(orders,repeat=3):
        ways = orders[a]*orders[b]*orders[c]*12**3
        total += ways
        withX += ways*(8 in (a,b,c))
        small += ways*(a+b+c<=70)
        smallX += ways*(a+b+c<=70 and 8 in (a,b,c))
    print('Certified triangle constructions: all, containing X, order <=70, both:',
          total,withX,small,smallX)
    ids = [X]+[next(i for i,F in enumerate(frags) if len(F)==n) for n in (26,36)]
    frames = [tuple(ports[i][s] for s in p) for i,p in zip(ids,((0,3,2,1),(3,1,0,2),(2,0,3,1)))]
    G,offsets = glued_ring(ids,frames)
    C = dict.fromkeys(edges(G),0)
    for k,(i,p) in enumerate(zip(ids,frames)):
        for (u,v),c in W[i,frozenset(p[:2])].items():
            C[edge(offsets[k]+u,offsets[k]+v)] = c
    check(G,C)
    gs = nx.to_graph6_bytes(G,nodes=sorted(G),header=False).strip()
    rebuilt = nx.from_graph6_bytes(gs)
    # graph6 output can follow the graph's iteration order; transport the
    # certificate explicitly and check it on the decoded graph.
    if edges(rebuilt) != edges(G):
        G2 = nx.Graph()
        G2.add_nodes_from(sorted(G))
        G2.add_edges_from(edges(G))
        gs = nx.to_graph6_bytes(G2,header=False).strip()
        rebuilt = nx.from_graph6_bytes(gs)
    check(rebuilt,C)
    print('Order-70 mixed triangle graph6:',gs.decode())
    print('Order-70 lex-edge digits:',''.join(str(C[e]) for e in edges(rebuilt)))
```
