```python
import base64, itertools as it, time, zlib
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# First close the ten-site family with two or three adjacencies among the
# ports. These are intersections, not representative fragments.
blob = r"""c-rlgF;0X)6o!A86?C$ZP1b@+tjr`fRK{ZC2`o4Q$Jl~mY&?O5B^FzI12fr^a0JRNEPV42fd!XnqJ`m4HaozVpU3~+113%S-_kF5bwimd?a<ZQ-th;)oh+{OGalTqX4b=o0d5f@1sfjF4uv4bLpV~Qk8?I0QhC4irBL%c-g~g3pApS<q_RBLTS(F6m|3+99pgh_j(8-v2pKU35Qn+azQP(#`de`)s}5Y^38|}3XxIij`DS}~gTOK#!6^;f29Iv?<E^R;J37J{lKyB^@_H*n#YfGA)>`5Yv14Yfsmo9X^jEZ}n3>eV*U+w%N`0^XQ#SnS<6KB6E-dIjt#-$>?r`#a;Ntl>xDGb?Dh>L;C5K@;z_D{N`xV0``LV@MB)8H^QU-bLL$NG6;Kssy$|*3&D!Ro7+%iOCh)=_Py#q5zMm7"""
raw=zlib.decompress(base64.b85decode(blob))
assert len(raw)==3*729
tabs=[int.from_bytes(raw[i:i+729],"little") for i in range(0,len(raw),729)]
def rows(t):
    while t:
        b=t&-t;i=b.bit_length()-1
        yield (i//324,i//18%18,i%18)
        t^=b
rec=[(a,b,d) for a,b,d in it.product(range(4),range(4),range(2))
     if a!=b and (3 not in (a,b) or d)]
rev={r:i for i,r in enumerate(rec)}
def ok(i,j):
    a,b,d=rec[i];e,f,h=rec[j]
    return a==f and b==e and d+h-(a==3)-(b==3)<=1
bare=set()
for a,*bs in it.product(range(4),repeat=4):
    if a in bs or bs.count(2)+(a==2)>1 or bs.count(3)+(a==3)>1:continue
    for ds in it.product(range(int(3 in [a,*bs]),2),repeat=3):
        bare.add(tuple(rev[a,b,d] for b,d in zip(bs,ds)))
wedge=set(rows(tabs[1]));tri=set(rows(tabs[2]))
T=[bare,tri,*[{tuple(r[(i-c)%3] for i in range(3)) for r in wedge} for c in range(3)]]
print("Sufficient tables: bare, triangle, wedge centred at each port:",[len(t) for t in T],flush=True)

P=nx.petersen_graph()
N=[sorted(P[u]) for u in range(10)]
aut=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
# act[v] maps the old site's type mask to the new site's type mask.
actions=[]
for p in aut:
    perm=[]
    for v in range(10):
        typ=[0,1,*[2+N[p[v]].index(p[u]) for u in N[v]]]
        perm.append([sum(1<<typ[i] for i in range(5) if m>>i&1) for m in range(32)])
    actions.append((list(p[v] for v in range(10)),perm))
comp=[[j for j in range(18) if ok(i,j)] for i in range(18)]
sup={r:sum(1<<k for k,t in enumerate(T) if r in t) for r in set.union(*T)}
W=Solver(name="g4")
last=0
def var():
    global last
    last+=1
    return last
def exactly(s,ls):
    s.add_clause(ls)
    for a,b in it.combinations(ls,2):s.add_clause([-a,-b])
def make_lookup(s, domain, rs):
    # Three support encodings, one for each possible output port.
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        lut={}
        for r in rs:lut.setdefault((r[i],r[j]),set()).add(r[k])
        for a,b in it.product(range(18),repeat=2):
            s.add_clause([-domain[i][a],-domain[j][b],
                          *[domain[k][c] for c in sorted(lut.get((a,b),()))]])
X=[[[var() for _ in rec] for _ in N[v]] for v in range(10)]
for v in range(10):
    for ls in X[v]:exactly(W,ls)
for v in range(10):
    for a,u in enumerate(N[v]):
        b=N[u].index(v)
        for i in range(18):W.add_clause([-X[v][a][i],*[X[u][b][j] for j in comp[i]]])
Y=[[var() for _ in T] for v in range(10)]
for v in range(10):
    # Reify frequent port-pair support clauses, activate by selected type.
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        for h,t in enumerate(T):
            lut={}
            for r in t:lut.setdefault((r[i],r[j]),set()).add(r[k])
            for a,b in it.product(range(18),repeat=2):
                W.add_clause([-Y[v][h],-X[v][i][a],-X[v][j][b],
                              *[X[v][k][c] for c in sorted(lut.get((a,b),()))]])
# Secondary solver: each reflected witness excludes a Cartesian box, not a
# single layout. Use a short mask-membership literal for each site.
S=Solver(name="g4")
H=[[1+31*v+i for i in range(31)] for v in range(10)]
def lit(v,m):return H[v][m-1]
for v in range(10):
    ch=[lit(v,1<<i) for i in range(5)]
    exactly(S,ch)
    for m in range(1,32):
        if m&(m-1):
            ls=[ch[i] for i in range(5) if m>>i&1]
            S.add_clause([-lit(v,m),*ls])
            for l in ls:S.add_clause([lit(v,m),-l])
S.add_clause([-lit(0,1)])
# Check ALL nonempty expansions, rather than only 5+.
def block(box):
    clauses=set()
    for p,pp in actions:
        clauses.add(tuple(sorted(-lit(p[v],pp[v][m]) for v,m in enumerate(box) if m!=31)))
    for c in clauses:S.add_clause(list(c))
    return len(clauses)
def graph_for(layout):
    # Only for diagnostics: a wedge prototype is a prism minus a vertex
    # IF its induced port shape is the requested wedge, not assumed here.
    return [(v,h,N[v]) for v,h in enumerate(layout)]
assert not W.solve(assumptions=[Y[v][0] for v in range(10)])
t0=time.monotonic();its=added=0;hist=Counter()
while time.monotonic()-t0<245:
    if not S.solve():
        print("MASTER UNSAT: every nonempty layout covered",flush=True)
        break
    model=set(S.get_model())
    layout=[next(i for i in range(5) if lit(v,1<<i) in model) for v in range(10)]
    if not W.solve(assumptions=[Y[v][i] for v,i in enumerate(layout)]):
        print("Insufficient INTERSECTION layout; not a counterexample:",graph_for(layout),flush=True)
        break
    m=set(W.get_model())
    triples=[tuple(next(i for i,x in enumerate(ls) if x in m) for ls in X[v]) for v in range(10)]
    assert all(r in T[h] for r,h in zip(triples,layout))
    assert all(ok(triples[v][i],triples[u][N[u].index(v)]) for v in range(10) for i,u in enumerate(N[v]))
    box=[sup[r] for r in triples]
    # Enlarge the rectangle by allowing independently chosen D counts per
    # endpoint as long as every combination still passes the join rule.
    local=[[[i] for i in r] for r in triples]
    for v in range(10):
        for i,u in enumerate(N[v]):
            a,b,d=rec[triples[v][i]]
            j=N[u].index(v)
            alt=rev.get((a,b,1-d))
            if alt is not None and all(ok(alt,q) for q in local[u][j]):local[v][i].append(alt)
    for v in range(10):
        for r in it.product(*local[v]):box[v]|=sup.get(r,0)
    assert all(m>>h&1 for m,h in zip(box,layout))
    added+=block(box);its+=1
    hist[sum(m.bit_count() for m in box)]+=1
    if its in (1,10,100,1000,10000):print("boxes",its,"clauses",added,"seconds",round(time.monotonic()-t0,2),flush=True)
else: print("Time limit; unresolved layouts remain")
print("Witness iterations",its,"symmetry blocks",added,"box sum-of-coordinate-sizes histogram",sorted(hist.items()))
print("If covered, labelled formal layouts",5**10-1,
      "ordered deletion/bare layouts with multiplicity",(1+24+3*4816)**10-1)
```
