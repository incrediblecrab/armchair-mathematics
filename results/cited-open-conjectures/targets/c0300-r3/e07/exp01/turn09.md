```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from fractions import Fraction
from math import lcm
import base64, zlib, warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

warnings.filterwarnings("ignore", category=UserWarning, module="networkx")

# Close the adjacent-squares branch, including noncubic hosts.
# If two squares share a two-edge path, the opposite vertices of K_{2,3}
# have closed-neighborhood union of size 5: 2+ceil(3*27/8)=13.
# Otherwise their union is the six-vertex ladder:
#       0--1--2
#       |  |  |
#       3--4--5
# For the independent triple 0,2,4, its closed neighborhood has at most
# eight vertices. Fewer than eight gives 3+ceil(3*25/8)=13. Hence 0,2
# have distinct external neighbors 6,7, and the remaining 24 vertices
# induce a tight residual. Apply the same argument to 3,5,1: vertices
# 3 and 5 must also be cubic. No connectivity assumption on the residual.

def unpack(text):
    return [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(text)).splitlines()]

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

B = nx.cycle_graph(8)
B.add_edges_from([(0,4),(3,7)])
C16 = unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4")
C24 = unpack("c-obc!488U42JJ}sjr9*5@I^z!7Lsy*<N7pe_18V4vS8KQ~AG^zlCWDI!opb;vE7r0eny#3dxggTVw&(%k=6Sk`l!9#&|n#ObKh&nh3FkSeC?H-XHO|lYI0cb!dyTCBis3$EyD4<;$xZu)C<@_v;VlzemkKAOHDOzZ>(^y7{=uex=g?cKzq%gS1}pu?#*JX++omf+VCo2Rt%#75rlSaDt~i2Tp!?iQ%~Z8yFeORs")
residuals = C24 + [nx.disjoint_union(H,B) for H in C16] + [nx.disjoint_union_all([B]*3)]
assert len(residuals)==23

def adj(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def oracle(A,w=None):
    if w is None:
        w=[1]*len(A)
    @cache
    def f(s):
        if not s:
            return 0
        b=s&-s; t=s^b; i=b.bit_length()-1
        return max(f(t),w[i]+f(t & ~A[i]))
    return f

# A port of the 24-residual can be used at most once. Enumerate all
# internal edges of the eight-vertex piece and all legal stub counts.
pieces=defaultdict(list)
ports=(3,5,6,7)
for mask in range(1<<6):
    P=nx.Graph()
    P.add_nodes_from(range(8))
    P.add_edges_from([(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5),(0,6),(2,7)])
    P.add_edges_from(e for i,e in enumerate(combinations(ports,2)) if mask>>i&1)
    if max(dict(P.degree()).values())>3 or any(nx.triangles(P).values()):
        continue
    for ds in product(*(range(3-P.degree(u)+1) for u in ports)):
        final=[P.degree(u)+d for u,d in zip(ports,ds)]
        if final[:2]!=[3,3] or min(final)<2:
            continue
        stubs=tuple(i for i,d in enumerate(ds) for _ in range(d))
        k=len(stubs)
        if not k:
            continue
        A=adj(P)
        # For each subset of piece ports used by an independent set,
        # record only the greatest size of such an independent set.
        needs=defaultdict(int)
        for s in range(256):
            if all(not(s>>i&1 and A[i]&s) for i in range(8)):
                pm=sum(1<<j for j,u in enumerate(ports) if s>>u&1)
                needs[pm]=max(needs[pm],s.bit_count())
        constraints=[]
        possible=True
        for pm,z in needs.items():
            if z<=3:
                continue
            block=tuple(i for i,j in enumerate(stubs) if pm>>j&1)
            if 3*(24-len(block))>8*(12-z):
                possible=False
                break
            constraints.append((block,12-z))
        if possible:
            pieces[k].append((P,stubs,constraints))
print("viable marked piece patterns by attachment count",
      {k:len(L) for k,L in sorted(pieces.items())},flush=True)

bank=defaultdict(list)
hosts=[]
def insert(g):
    key=nx.weisfeiler_lehman_graph_hash(g,iterations=6)
    if any(nx.is_isomorphic(g,h) for h in bank[key]):
        return False
    if not nx.check_planarity(g)[0]:
        return False
    bank[key].append(g);hosts.append(g)
    return True

for rid,R in enumerate(residuals):
    A=adj(R)
    V=(1<<24)-1
    f=oracle(A)
    assert f(V)==9 and all(2<=r.bit_count()<=3 for r in A)
    rp=tuple(v for v in R if R.degree(v)==2)
    if not rp:
        continue
    components=list(nx.connected_components(R))
    autos=[tuple(p[v] for v in rp) for p in nx.algorithms.isomorphism.GraphMatcher(R,R).isomorphisms_iter()]
    index={v:i for i,v in enumerate(rp)}
    new=0
    for k,L in pieces.items():
        if k>len(rp):
            continue
        done=set()
        for X in combinations(rp,k):
            if X in done:
                continue
            inds=[index[v] for v in X]
            done.update(tuple(sorted(p[i] for i in inds)) for p in autos)
            if any(not c.intersection(X) for c in components):
                continue
            h=R.copy()
            h.add_edges_from((24,v) for v in X)
            if not nx.check_planarity(h)[0]:
                continue
            exact=[f(V^sum(1<<v for i,v in enumerate(X) if s>>i&1)) for s in range(1<<k)]
            for P,stubs,constraints in L:
                # A permutation assigns the k distinct residual ports to
                # ordered piece stubs. Equal stubs at a vertex are unordered.
                for p in permutations(range(k)):
                    if any(stubs[i]==stubs[i-1] and p[i]<p[i-1] for i in range(1,k)):
                        continue
                    if any(exact[sum(1<<p[i] for i in block)]>bound for block,bound in constraints):
                        continue
                    G=nx.disjoint_union(R,P)
                    G.add_edges_from((X[p[i]],24+ports[j]) for i,j in enumerate(stubs))
                    new+=insert(G)
    f.cache_clear()
    if new:
        print("residual",rid,"components",len(components),"ports",len(rp),"new types",new,flush=True)

def maximal(g):
    for u,v in combinations([i for i in g if g.degree(i)<3],2):
        if g.has_edge(u,v) or g[u].keys() & g[v].keys():
            continue
        h=g.copy();h.add_edge(u,v)
        if nx.check_planarity(h)[0]:
            return False
    return True

def eight(g):
    top=256;cnf=[]
    for i in g:
        e=CardEnc.equals(list(range(8*i+1,8*i+9)),3,top_id=top)
        cnf.extend(e.clauses);top=e.nv
    for u,v in g.edges():
        cnf.extend([-(8*u+c),-(8*v+c)] for c in range(1,9))
    u,v=next(iter(g.edges()))
    cnf.extend([[8*u+c] for c in (1,2,3)]+[[8*v+c] for c in (4,5,6)])
    with Solver(name="g3",bootstrap_with=cnf) as s:
        s.conf_budget(18000)
        if s.solve_limited() is not True:
            return None
        pos=set(s.get_model())
    return [(sum(1<<v for v in g if 8*v+c in pos),Fraction(1,8)) for c in range(1,9)]

def test(g):
    A=adj(g);V=(1<<32)-1
    f=oracle(A)
    assert f(V)==12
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
              "8 alpha_w",8*aw,"3 w(V)",3*sum(w),flush=True)
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as s:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            if c:
                for k in range(j+1,32):
                    if c&rows[k]:
                        s.add_clause([~i,~j,~k])
        if s.solve():
            T=[x-1 for x in s.get_model() if 1<=x<=32][:6]
            separate([4+int(i in T) for i in g])
            return None
    cert=eight(g)
    if cert is None:
        order=np.random.default_rng(42).permutation(len(ms))
        for k in sorted({min(len(ms),t) for t in (160,640,len(ms))}):
            js=order[:k]
            lp=linprog(np.zeros(k),A_eq=M[:,js],b_eq=[3/8]*32,method="highs-ds")
            if lp.status==2:
                continue
            assert lp.success
            ix=np.flatnonzero(lp.x>1e-10)
            import sympy as sp
            x,free=sp.Matrix(M[:,js[ix]].tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
            assert not free.rows
            cert=[(ms[js[i]],Fraction(int(a.p),int(a.q))) for i,a in zip(ix,x)]
            break
    if cert is None:
        lp=linprog([0]*32+[1],A_ub=np.column_stack([M.T,-np.ones(len(ms))]),b_ub=np.zeros(len(ms)),
                   A_eq=[[1]*32+[0]],b_eq=[1],bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
        assert lp.success
        w=[round(float(t)*10**12) for t in lp.x[:32]]
        shift=1+2*sum(map(abs,w))
        separate([a+shift for a in w])
        return None
    assert {m for m,p in cert}<=set(ms) and all(p>=0 for m,p in cert) and sum(p for m,p in cert)==1
    assert all(sum(p for m,p in cert if m>>v&1)==Fraction(3,8) for v in g)
    return len(ms),cert

sat=[g for g in hosts if maximal(g)]
print("all adjacent-square tight hosts by edge count",dict(sorted(Counter(g.number_of_edges() for g in hosts).items())),
      "edge-maximal in original class",dict(sorted(Counter(g.number_of_edges() for g in sat).items())),flush=True)
print("packed edge-maximal graph6",base64.b85encode(zlib.compress("\n".join(map(g6,sat)).encode(),9)).decode(),flush=True)
sizes=[];supports=Counter()
for i,g in enumerate(sat):
    ans=test(g)
    if ans is None:
        break
    n,c=ans;sizes.append(n);supports[len(c)]+=1
    if i==0:
        d=lcm(*(p.denominator for m,p in c))
        print("example",g6(g),"12-sets",n,"denominator",d,"masks and numerators",
              [(f"{m:08x}",int(d*p)) for m,p in c],flush=True)
print("exact balance certified",len(sizes),"support sizes",dict(supports),
      "12-set range",(min(sizes),max(sizes)) if sizes else None,flush=True)
```
