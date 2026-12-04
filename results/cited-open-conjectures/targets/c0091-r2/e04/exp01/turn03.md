```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import base64, zlib, shutil
import networkx as nx
from pysat.solvers import Solver

enc = r"""c-nQB$&TAF42JLXQk0^2=)fps!2|fvgNx>nW6<}%l+;Q}$^f(RGk<ZBXl48U_ZI=+y#3j}e&v7ATpRq@0L^lP4ZiImEtjKb_GUTRvRiX~`D_7T9SE@C?wi%HC+uVmgO#5RD6Onu*=n1WSGp$!SFH$H_bzqO#AgHGOFqliBU=5Yt-KmNYkRBbXG3od0Iy)AHN}hQZ_OI32d=k91v6NYY@~jMR>|`Q#p>U}dO>*>rIq?Xb~uGDSvR&_(HdHZN_DJ*&EX3)OVzM;WTmrQ7>95+W<Y2z4&U&Bk>)8GWh2?MV=@-a9O-f_7QsDN+p&A|`^0#?)eLM0i^OnSabVneYv!7fMNPOyhM4kmGj<V!-@0bCN02oAjFF#nc;N>|J@Osf<GD&T>vKOut(Sq-+y}-zDs?e)W@mM&y`AL1XRoZc4w`$~gTC8?b(+w@8CW?>_TpG{Z_B))ADv%2gV9gz-F6a_rc<m;E9zgbd0~n+Yc8Of;S-bDZDiyJSHCA3qk5B{pEL3U84G>ub1Tj}f;>kLwdWDKz1#cMzCTpo#k?N+M@+=|P(8vlLvk#OjzuueLGD4#{2}{?Z7xCd6ZMR&=CJ4-jNB8!X-&B&g4z?Am2>-)^DHt~*sAsfrWt7q)A>c_tKT}XJeSrkhcb6_|DF@SSeLb{OPss5<j}<;7}YuqEXP8AIu@7f0*Q6&Iia~g&p3B-Hc!1LBFl5vY!knhd(ZCtM_z9om`yqOW5^-)D6Kctr83fVGrtte+>h(R>-iaDKVsN3UvnRG@HO|5QIB#CV}8VPoHIt_GitgS<2lHhe#Y2uqqo(By@vUj?{QH3-q-9Xdjg(==20}wsF~hJ!#hCS1&P@i<9$tAc<>W*KJ;f=%=w_^JQ_LYLx29noDXWwi+d<<(yfan-QD8o>X-#Jchx+za-Kc(JhL*thtAK+{2n^Lb~7I1OzfD(S>CsB(*1?*XI^U7d-X&!zjNlAqSjsi`1TyXP72Aq<$82CSFy;NiF-S38mBZ*&QEA+znUM!{6ybRojYpH+N0s#6F(Qo92{ttJ~Iq8E9{!o>{NAuw>)Fw69@k~$nQVu*#JN"""
seeds = zlib.decompress(base64.b85decode(enc)).splitlines()
assert len(set(seeds)) == len(seeds) == 138
F = nx.from_graph6_bytes(b"FFqbG")
print("Local compilers:", {s:shutil.which(s) for s in ("c++","g++","cc")})

def norm(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

states = [w for w in product(range(4), repeat=4)
          if w == norm(w) and w[0]!=w[2] and w[1]!=w[3]]
rev = [states.index(norm(w[2:]+w[:2])) for w in states]
bad3 = list(permutations(range(4),3)) + [(i,i,i) for i in range(4)]
pairs = list(combinations(range(4),2))
def x(v,i): return 4*v+i+1

def treechords(G):
    U = nx.utils.UnionFind(G)
    T,D = [],[]
    for a,b in sorted(tuple(sorted(e)) for e in G.edges()):
        if U[a] == U[b]:
            D.append((a,b))
        else:
            T.append((a,b))
            U.union(a,b)
    assert len(T) == len(G)-1
    return T,D

def lift(n,T,D,m):
    H = nx.Graph()
    H.add_nodes_from(range(2*n))
    for (u,v),f in [(e,0) for e in T]+[(e,m>>i&1) for i,e in enumerate(D)]:
        H.add_edges_from(((2*u,2*v+f),(2*u+1,2*v+1-f)))
    return H

def formula(G, ordinary):
    C = []
    for v in G:
        C.append([x(v,i) for i in range(4)])
        C.extend([-x(v,i),-x(v,j)] for i,j in pairs)
    for u,v in G.edges():
        C.extend([-x(u,i),-x(v,i)] for i in range(4))
    for v in ordinary:
        a,b,c = sorted(G[v])
        C.extend([-x(a,i),-x(b,j),-x(c,k)] for i,j,k in bad3)
    return C

def relation(H,p):
    n = len(H)
    G = H.copy()
    V = (2*p,2*p+1,n,n+1)
    G.add_edges_from(((V[0],n),(V[1],n+1)))
    C = formula(G,range(n))
    witnesses = {}
    with Solver(name='g3', bootstrap_with=C) as S:
        for i,w in enumerate(states):
            if S.solve(assumptions=[x(v,a) for v,a in zip(V,w)]):
                M = set(S.get_model())
                c = tuple(next(a for a in range(4) if x(v,a) in M) for v in range(n+2))
                assert tuple(c[v] for v in V)==w
                assert all(c[u]!=c[v] for u,v in G.edges())
                assert all(len({c[u] for u in G[v]})==2 for v in range(n))
                witnesses[i] = c
    return witnesses

def joined(A,p,B,q):
    G = nx.disjoint_union(A,B)
    G.add_edges_from((2*p+s,len(A)+2*q+s) for s in range(2))
    return G

def hasF(G):
    # In a connected cubic graph every FFqbG copy has exactly one outgoing edge.
    for u,v in list(nx.bridges(G)):
        G.remove_edge(u,v)
        sides = list(nx.connected_components(G))
        G.add_edge(u,v)
        if any(len(side)==7 and nx.is_isomorphic(G.subgraph(side),F) for side in sides):
            return True
    return False

def unrestricted(G):
    n = len(G)
    E = {p:i for i,p in enumerate(combinations(range(n),2),1)}
    def e(u,v): return E[min(u,v),max(u,v)]
    C = [[-e(u,v)] for u,v in G.edges()]
    for a,b,c in combinations(range(n),3):
        p,q,r = e(a,b),e(b,c),e(a,c)
        C.extend(([-p,-q,r],[-p,-r,q],[-q,-r,p]))
    for v in G:
        a,b,c = G[v]
        p,q,r = e(a,b),e(b,c),e(a,c)
        C.extend(([p,q,r],[-p,-q],[-p,-r],[-q,-r]))
    with Solver(name='g3', bootstrap_with=C) as S:
        if not S.solve(): return None
        M = set(S.get_model())
    c = [min([v]+[u for u in range(v) if e(u,v) in M]) for v in range(n)]
    assert all(c[u]!=c[v] for u,v in G.edges())
    assert all(len({c[w] for w in G[v]})==2 for v in G)
    return c

# Independently verify the obstruction without imposing a palette bound.
assert not any(all(w[u]!=w[v] for u,v in F.edges()) and
               all(len({w[u] for u in F[v]})==2 for v,d in F.degree() if d==3)
               for w in product(range(7),repeat=7) if norm(w)==w)
p, = [v for v,d in F.degree() if d==2]
T,D = treechords(F)
A = {m:lift(7,T,D,m) for m in range(1,1<<len(D))}
assert all(nx.is_connected(H) and not list(nx.bridges(H)) for H in A.values())
fr = {m:relation(H,p) for m,H in A.items()}
print("States (ports then exteriors):",states,"F chords:",D)
print("F nontrivial lifts; mask -> four-state bitset:",
      {m:sum(1<<i for i in W) for m,W in fr.items()}, flush=True)

counts = defaultdict(Counter)
bhist = defaultdict(Counter)
examples = []
for seed in seeds:
    G = nx.from_graph6_bytes(seed)
    n = len(G)
    assert set(G.subgraph(range(7)).edges()) == set(F.edges())
    B = nx.relabel_nodes(G.subgraph(range(7,n)),lambda v:v-7,copy=True)
    q, = [v for v,d in B.degree() if d==2]
    assert G.has_edge(p,q+7)
    t,d = treechords(B)
    count = counts[2*n]
    # F-voltage zero gives two actual copies of F; only B-voltage zero
    # simultaneously would give the excluded disconnected cover.
    count["F zero"] += (1<<len(d))-1
    for b in range(1<<len(d)):
        H = lift(len(B),t,d,b)
        # A is connected, bridgeless, and too large to lie on a seven-vertex
        # shore. Contracting A therefore preserves existence of such an F shore
        # outside A, independently of the nonzero F voltage.
        if hasF(joined(A[1],p,H,q)):
            count["F elsewhere"] += len(A)
            continue
        br = relation(H,q)
        bhist[2*n][sum(1<<i for i in br)] += 1
        for a,W in fr.items():
            i = next((i for i in W if rev[i] in br),None)
            if i is not None:
                # Glue actual witnesses, not just signatures. Colour permutations
                # with the same boundary action give the same join validity.
                ca,cb = W[i],br[rev[i]]
                w = states[i]
                perm = dict(zip(states[rev[i]],w[2:]+w[:2]))
                perm.update(zip(sorted(set(range(4))-perm.keys()),
                                sorted(set(range(4))-set(perm.values()))))
                assert len(set(perm.values()))==4
                assert all(ca[len(A[a])+s]==perm[cb[2*q+s]] and
                           ca[2*p+s]==perm[cb[len(H)+s]] for s in range(2))
                count["four"] += 1
            else:
                J = joined(A[a],p,H,q)
                with Solver(name="g3",bootstrap_with=formula(J,J)) as S:
                    assert not S.solve()
                c = unrestricted(J)
                count["unrestricted UNSAT" if c is None else "HIT"] += 1
                if len(examples)<8 or c is not None:
                    print("Four-reject",seed.decode(),"F chords",D,"B chords",d,
                          "F mask",a,"B mask",b,"upper witness",c,flush=True)
                    examples.append((seed,a,b))
                if c is not None:
                    raise SystemExit
print("Mask counts by cover order:",{n:dict(c) for n,c in sorted(counts.items())})
print("B relation bitset histograms (F-free only):",
      {n:dict(c) for n,c in sorted(bhist.items())})
assert sum(sum(c.values()) for c in counts.values()) == sum(
    (1<<(len(nx.from_graph6_bytes(s))//2+1))-1 for s in seeds)
```
