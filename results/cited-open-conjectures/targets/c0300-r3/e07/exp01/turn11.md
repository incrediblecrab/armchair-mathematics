```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from fractions import Fraction
import base64, zlib, warnings
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")

# Close the nonadditive 2-edge-cut branch, in particular the remaining
# cubic hosts. For a 2+6 split modulo 8, write the side orders as
# 8k+2, 8l+6. Avoiding both cut endpoints on the first side gives
# alpha >=3k there, forcing equality and alpha=3l+3 on the second.
# Every maximum set on the second side uses BOTH endpoints: otherwise
# avoid its one possible conflict on the first side, obtaining 13.
# Adding a length-three path between the second-side endpoints gives
# a tight graph of order 8l+8: its two adjacent new vertices contribute
# at most one, and neither is available to a second-side maximum set.
# Thus both input pieces are recoverable from the known tight catalogs.
#
# 0+0 cuts are additive (avoid both cut endpoints on either side);
# 4+4 is impossible (avoid one on each side). For noncubic graphs:
# 3+5 is impossible (avoid both on the 5 side); for 1+7, all maximum
# sets of the 1 side must contain both terminals, since the 7 side
# can avoid one terminal without dropping below its HT floor. Adding
# the same length-three path on the 1 side then violates HT.
# We exclude only the circular case 8k+2=2, which cannot occur cubically.

def unpack(s):
    return [nx.from_graph6_bytes(t) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()

B=nx.cycle_graph(8)
B.add_edges_from([(0,4),(3,7)])
C16=unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4")
C24=unpack("c-obc!488U42JJ}sjr9*5@I^z!7Lsy*<N7pe_18V4vS8KQ~AG^zlCWDI!opb;vE7r0eny#3dxggTVw&(%k=6Sk`l!9#&|n#ObKh&nh3FkSeC?H-XHO|lYI0cb!dyTCBis3$EyD4<;$xZu)C<@_v;VlzemkKAOHDOzZ>(^y7{=uex=g?cKzq%gS1}pu?#*JX++omf+VCo2Rt%#75rlSaDt~i2Tp!?iQ%~Z8yFeORs")
conn={8:[B],16:C16,24:C24}
allcores={8:[B],16:C16+[nx.disjoint_union(B,B)],
          24:C24+[nx.disjoint_union(h,B) for h in C16]+[nx.disjoint_union_all([B]*3)]}

def adj(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def oracle(A,w=None):
    if w is None:
        w=[1]*len(A)
    @cache
    def f(s):
        if not s:
            return 0
        b=s&-s;t=s^b;i=b.bit_length()-1
        return max(f(t),w[i]+f(t&~A[i]))
    return f

class Types:
    def __init__(self):
        self.b=defaultdict(list)
        self.L=[]
    def add(self,g,marked=False):
        k=nx.weisfeiler_lehman_graph_hash(g,iterations=5,node_attr="mark" if marked else None)
        match=(lambda a,b:a["mark"]==b["mark"]) if marked else None
        if any(nx.is_isomorphic(g,h,node_match=match) for h in self.b[k]):
            return False
        self.b[k].append(g);self.L.append(g)
        return True

def rootmark(g,u,v):
    nx.set_node_attributes(g,{i:int(i in (u,v)) for i in g},"mark")
    return g

def terminals(g):
    return [i for i in g if g.nodes[i]["mark"]]

def second(n):
    bank=Types()
    for h in conn[n]:
        for x,y in h.edges():
            if h.degree(x)!=2 or h.degree(y)!=2:
                continue
            u,=set(h[x])-{y}
            v,=set(h[y])-{x}
            if u==v:
                continue
            g=h.copy();g.remove_nodes_from([x,y])
            if not nx.is_connected(g):
                continue
            g=nx.convert_node_labels_to_integers(rootmark(g,u,v),ordering="sorted")
            u,v=terminals(g);A=adj(g);V=(1<<len(g))-1
            f=oracle(A);a=3*n//8
            valid=(f(V)==a and all(f(V^t)==a-1 for t in [1<<u,1<<v,(1<<u)|(1<<v)]))
            f.cache_clear()
            if valid:
                bank.add(g,True)
    return bank.L

def first(n):
    bank=Types()
    for r in allcores[n]:
        A=adj(r);V=(1<<n)-1;f=oracle(A);a=f(V)
        ps=[i for i in r if r.degree(i)==2]
        comps=list(nx.connected_components(r))
        autos=[p for p in nx.algorithms.isomorphism.GraphMatcher(r,r).isomorphisms_iter()]
        for ab in (True,False):
            # With ab absent the two new vertices must collectively
            # hit all maximum sets of r. Every used site is distinct.
            choices=[z for t in (range(0,2) if ab else range(1,3))
                     for z in combinations(ps,t) if len(z)!=2 or not r.has_edge(*z)]
            seen=set()
            for X,Y in combinations(choices,2):
                if set(X)&set(Y):
                    continue
                key=tuple(sorted((X,Y)))
                if key in seen:
                    continue
                seen.update(tuple(sorted((tuple(sorted(p[i] for i in X)),tuple(sorted(p[i] for i in Y)))))
                            for p in autos)
                sites=set(X)|set(Y)
                if any(not c&sites for c in comps):
                    continue
                if not ab and f(V^sum(1<<v for v in sites))>=a:
                    continue
                g=r.copy();g.add_nodes_from([n,n+1])
                g.add_edges_from((n,i) for i in X);g.add_edges_from((n+1,i) for i in Y)
                if ab:
                    g.add_edge(n,n+1)
                if not nx.is_connected(g):
                    continue
                h=g.copy();h.add_edge(n,n+1)
                if nx.check_planarity(h)[0]:
                    bank.add(rootmark(g,n,n+1),True)
        f.cache_clear()
    return bank.L

def maximal(g):
    for u,v in combinations([i for i in g if g.degree(i)<3],2):
        if g.has_edge(u,v) or g[u].keys() & g[v].keys():
            continue
        h=g.copy();h.add_edge(u,v)
        if nx.check_planarity(h)[0]:
            return False
    return True

hosts=Types()
for n in [8,16,24]:
    R=second(32-n)
    L=first(n) if R else []
    c=Counter()
    for g in L:
        u,v=terminals(g)
        for h in R:
            x,y=terminals(h)
            for s,t in [(x,y),(y,x)]:
                j=nx.disjoint_union(g,h)
                j.add_edges_from([(u,len(g)+s),(v,len(g)+t)])
                assert nx.check_planarity(j)[0]
                if maximal(j) and hosts.add(j):
                    c[j.number_of_edges()]+=1
    print("cut",n+2,30-n,"inequivalent first and second poles",len(L),len(R),
          "new edge-maximal types by edge count",dict(c),flush=True)

def test(g):
    A=adj(g);V=(1<<32)-1;f=oracle(A)
    assert nx.is_connected(g) and nx.check_planarity(g)[0] and not any(nx.triangles(g).values())
    assert max(map(int.bit_count,A))<=3 and f(V)==12
    def walk(s,m):
        if not s:
            yield m
            return
        b=s&-s;t=s^b;u=t&~A[b.bit_length()-1]
        if f(t)==f(s):
            yield from walk(t,m)
        if 1+f(u)==f(s):
            yield from walk(u,m|b)
    ms=list(walk(V,0));f.cache_clear()
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        aw=oracle(A,w)(V)
        assert min(w)>=0 and 8*aw<3*sum(w)
        print("COUNTEREXAMPLE graph6",g6(g),"weights",w,"alpha_w",aw,
              "comparison",8*aw,3*sum(w),flush=True)
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sat:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            for k in range(j+1,32):
                if c&rows[k]:
                    sat.add_clause([~i,~j,~k])
        if sat.solve():
            T=[x-1 for x in sat.get_model() if 1<=x<=32][:6]
            separate([4+int(i in T) for i in g])
            return None
    clauses=[];top=256
    for i in g:
        e=CardEnc.equals(list(range(8*i+1,8*i+9)),3,top_id=top)
        clauses.extend(e.clauses);top=e.nv
    for i,j in g.edges():
        clauses.extend([-(8*i+c),-(8*j+c)] for c in range(1,9))
    u,v=next(iter(g.edges()))
    clauses.extend([[8*u+c] for c in (1,2,3)]+[[8*v+c] for c in (4,5,6)])
    cert=None
    with Solver(name="g3",bootstrap_with=clauses) as sat:
        sat.conf_budget(18000)
        if sat.solve_limited() is True:
            pos=set(sat.get_model())
            cert=[(sum(1<<v for v in g if 8*v+j in pos),Fraction(1,8)) for j in range(1,9)]
    if cert is None:
        lp=linprog(np.zeros(len(ms)),A_eq=M,b_eq=[3/8]*32,method="highs-ds")
        if lp.success:
            import sympy as sp
            ix=np.flatnonzero(lp.x>1e-10)
            x,free=sp.Matrix(M[:,ix].tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
            assert not free.rows
            cert=[(ms[i],Fraction(int(z.p),int(z.q))) for i,z in zip(ix,x)]
        else:
            assert lp.status==2
            dual=linprog([0]*32+[1],A_ub=np.column_stack([M.T,-np.ones(len(ms))]),
                         b_ub=np.zeros(len(ms)),A_eq=[[1]*32+[0]],b_eq=[1],
                         bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
            assert dual.success
            w=[round(float(t)*10**12) for t in dual.x[:32]];shift=1+2*sum(map(abs,w))
            separate([a+shift for a in w])
            return None
    assert {m for m,p in cert}<=set(ms) and min(p for m,p in cert)>=0 and sum(p for m,p in cert)==1
    assert all(sum(p for m,p in cert if m>>v&1)==Fraction(3,8) for v in g)
    return len(ms),cert

stats=Counter();examples={}
for g in hosts.L:
    out=test(g)
    if out is None:
        break
    a,c=out;edges=g.number_of_edges()
    stats[edges]+=1
    if edges not in examples:
        examples[edges]=(g6(g),a,[(f"{m:08x}",str(p)) for m,p in c])
print("exact balance certified by edge count",dict(stats),"examples",examples,flush=True)
print("packed graph6",base64.b85encode(zlib.compress("\n".join(map(g6,hosts.L)).encode(),9)).decode(),flush=True)
```
