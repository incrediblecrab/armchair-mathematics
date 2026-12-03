```python
import time
from functools import lru_cache
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Pilot the actual mixture search on real, restrictive lobes: the ten
# ordinary-minimal representatives and the twelve reported first for the
# full seam alphabet. Do not equate failure of a uniform strategy with UNSAT.
roots = list(dict.fromkeys([
    ("IQ`H_^?KG",9),("GRou?[",0),("M@C]?M?gJ??HOGA@_",2),
    ("MH?U?\\?EL??`_GA@_",6),("Gr`H_[",0),("MR`H_^????_B?K?B_",0),
    ("IB`H_^?gG",1),("MB_}??@?WE?Fg?Q?_",1),("MX`?_cK?{?G@B??B_",12),
    ("MHC]?K?gK@?HOGA@_",10),
    ("IRoI@MADG",0),("GRou?[",4),("Gr`H_[",0),("MRo}?C@?GA?B?K?B_",4),
    ("GRou?[",0),("IR`H_Z??w",0),("MX`G_c??y?@D_A@G_",8),
    ("IwC]?Wo?w",8),("IR`H_Z??w",8),("Kp@H_]?AI_?F",1),
    ("KGC]?Z?gH_?X",1),("M@?]?\\?gK?K@E??I_",12)
]))
R=(1,1,2,3)
Q=list(product(*(range(r+1) for r in R)))
P=[(int(c!=0),int(c!=1),a,b) for c in range(4)
   for a in ([0] if c==2 else [1,2]) for b in ([0] if c==3 else [1,2,3])]
perms=list(permutations(range(3)))
def exact_table(code,v):
    h=nx.from_graph6_bytes(code.encode()); ports=sorted(h[v])
    assert len(ports)==3 and not any(h.has_edge(a,b) for a,b in combinations(ports,2))
    h.remove_node(v)
    order=sorted(h); D=dict(nx.all_pairs_shortest_path_length(h)); n=len(h)
    assert nx.is_connected(h)
    nb=[sum(1<<j for j,y in enumerate(order) if D[x][y]==1) for x in order]
    balls={r:[sum(1<<j for j,y in enumerate(order) if D[x][y]<=r) for x in order] for r in (2,3)}
    ports=[order.index(x) for x in ports]; pm=sum(1<<x for x in ports)
    full=(1<<n)-1
    def pack(av,r,cur=0):
        yield cur
        while av:
            b=av&-av; av^=b
            yield from pack(av&~balls[r][b.bit_length()-1],r,cur|b)
    def near(s):
        z=0
        while s:
            b=s&-s;s^=b;z|=nb[b.bit_length()-1]
        return z
    out=np.zeros((17,17,17),bool)
    for B in pack(full,3):
        for A in pack(full^B,2):
            U=full^(A|B); unseen=U; ones=0; flips=[]; valid=True
            while unseen and valid:
                f=unseen&-unseen; cc=0; side=0
                while f:
                    z=near(f)
                    if z&f:
                        valid=False;break
                    if side:ones|=f
                    cc|=f;f=z&U&~cc;side^=1
                unseen&=~cc
                if cc&pm:flips.append(cc&pm)
            if not valid:continue
            for mask in range(1<<len(flips)):
                o=ones
                for j,u in enumerate(flips):
                    if mask>>j&1:o^=u
                row=[]
                for x in ports:
                    b=1<<x
                    a=0 if A&b else 1 if A&nb[x] else 2
                    d=0 if B&b else 1 if B&nb[x] else 2 if B&balls[2][x] else 3
                    c=2 if not a else 3 if not d else int(bool(o&b))
                    row.append(P.index((int(c!=0),int(c!=1),a,d)))
                out[tuple(row)]=True
    return out

exact={}; origins={}
for code,v in roots:
    x=exact_table(code,v)
    for p in perms:
        y=x.transpose(p)
        key=np.packbits(y.ravel(),bitorder="little").tobytes()
        if key not in exact: exact[key]=y;origins[key]=(code,v,p)
ordered=sorted(exact,key=lambda k:(int.from_bytes(k,"little").bit_count(),k))
mins=[]
for k in ordered:
    i=int.from_bytes(k,"little")
    if not any((i&t)==t for _,t in mins):mins.append((k,i))
types=[origins[k] for k,_ in mins]; N=len(types)
print("pilot rooted representatives",len(roots),"distinct labelled exact tables",len(exact),
      "inclusion-minimal",N,flush=True)
X=np.stack([exact[k] for k,_ in mins])
dom=[[i for i,p in enumerate(P) if all(a>=b for a,b in zip(p,q))] for q in Q]
def translate(x,axis):
    shape=list(x.shape);shape.pop(axis)
    return np.stack([np.take(x,g,axis=axis).any(axis=axis) if g else np.zeros(shape,bool)
                     for g in dom],axis=axis)
# Independently choosing complementary distance lower bounds at the two
# ends is equivalent to choosing a compatible pair of actual profiles.
Y=X
for axis in (1,2,3): Y=translate(Y,axis)
count=Y.sum(axis=0)
packed=np.packbits(Y,axis=0,bitorder="little").transpose(1,2,3,0).copy()
ALL=(1<<N)-1
@lru_cache(None)
def supp(q): return int.from_bytes(packed[q].tobytes(),"little")

def forbidden(table):
    # Minimal nonmembers of a down-set. Encode requirements by literals
    # "coordinate >= k"; within a port these are numbered 1 through 7.
    b=(~table).reshape((2,2,3,4)*3); f=b.copy()
    for ax in range(12):
        pred=np.roll(b,1,axis=ax)
        sl=[slice(None)]*12;sl[ax]=0;pred[tuple(sl)]=False
        f&=~pred
    return [tuple(7*(j//4)+sum(R[:j%4])+int(k) for j,k in enumerate(row) if k)
            for row in np.argwhere(f)]
actual=[forbidden(y) for y in Y]
levels=sorted({N,(99*N+99)//100,(90*N+99)//100,(70*N+99)//100,(45*N+99)//100},reverse=True)
level_cl=[forbidden(count>=t) for t in levels]
swap=[Q.index((b,a,c,d)) for a,b,c,d in Q]
bar=[Q.index(tuple(r-a for r,a in zip(R,q))) for q in Q]
print("contract thresholds:",[(t,int((count>=t).sum())) for t in levels],flush=True)

def experiment(name,g,seconds):
    deadline=time.monotonic()+seconds
    n=len(g); nb=[sorted(g[u]) for u in g]
    edges=sorted(tuple(sorted(e)) for e in g.edges); ei={e:i for i,e in enumerate(edges)}
    tab=[[0] for u in g]; base=[]
    for i,(u,v) in enumerate(edges):
        for c,r in enumerate(R):
            off=7*i+sum(R[:c])
            for k in range(1,r):base.append([-(off+k+1),off+k])
    for u in g:
        for v in nb[u]:
            off=7*ei[min(u,v),max(u,v)]
            for c,r in enumerate(R):
                for k in range(1,r+1):
                    tab[u].append(off+sum(R[:c])+k if u<v else -(off+sum(R[:c])+r+1-k))
    def translate_cl(u,cs,guard=0):
        return [([-guard] if guard else [])+[-tab[u][lit] for lit in a] for a in cs]
    def guard(u,j):return 7*len(edges)+1+len(levels)*u+j
    for u in g:
        for j,cs in enumerate(level_cl):
            base.extend(translate_cl(u,cs,guard(u,j)))
    @lru_cache(maxsize=512)
    def at(u,i):return translate_cl(u,actual[i])
    autos=[]
    for f in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        autos.append([(f[u],tuple(nb[u].index(next(w for w in nb[u] if f[w]==v))
                                  for v in nb[f[u]])) for u in g])
    its=0
    def witness(sel):
        with Solver(name="g4",bootstrap_with=base) as s:
            for u,i in enumerate(sel):s.append_formula(at(u,i))
            if not s.solve():return None
            m=s.get_model(); keep=[]
            # Prefer witnesses that work unchanged at entirely unspecified
            # vertices, then maximize local support at remaining vertices.
            seq=list(range(n));rot=its%n;seq=seq[rot:]+seq[:rot]
            locked=set()
            for j in range(len(levels)):
                for u in seq:
                    if u in locked:continue
                    a=guard(u,j)
                    if s.solve(assumptions=keep+[a]):
                        keep.append(a); locked.add(u);m=s.get_model()
            m=set(m); rows=[]
            for u,i in enumerate(sel):
                row=[]
                for j in range(3):
                    q=tuple(sum(tab[u][7*j+sum(R[:c])+k] in m for k in range(1,r+1))
                            for c,r in enumerate(R))
                    row.append(Q.index(q))
                row=tuple(row);assert Y[(i,)+row];rows.append(row)
            assert all(bar[rows[u][nb[u].index(v)]]==rows[v][nb[v].index(u)] for u,v in edges)
            return rows

    # The outer SAT model requests locally absent contract triples. Pick
    # an actual table avoiding all requested triples, or learn a positive
    # clause from a cover of every type. A globally compatible witness
    # adds a negative clause excluding the entire box of admitting types.
    keys={}; atoms=[[] for _ in g]; nc=0; theory=0; blocked=set(); arities=Counter()
    def atom(u,t):
        k=(u,t)
        if k not in keys:
            keys[k]=len(keys)+1;atoms[u].append((keys[k],t))
        return keys[k]
    with Solver(name="g4") as s:
        while time.monotonic()<deadline:
            if not s.solve():
                print(name,"EXHAUSTED; all",N**n,"minimal labelled table choices colourable;",
                      "concrete solves",its,"witness boxes",nc,"theory clauses",theory,
                      "box arities",dict(arities),flush=True)
                return
            m=set(s.get_model() or []);sel=[];ok=True
            for u in g:
                false=[(a,t) for a,t in atoms[u] if -a in m]
                false.sort(key=lambda z:-z[1].bit_count())
                avail=ALL; prefix=[];core=[]
                for a,t in false:
                    if t&avail:
                        prefix.append(avail);core.append((a,t));avail&=~t
                    if not avail:break
                if avail:
                    sel.append((avail&-avail).bit_length()-1)
                else:
                    tail=0; cl=[]
                    for (a,t),pre in zip(reversed(core),reversed(prefix)):
                        if pre&~tail:cl.append(a);tail|=t
                    assert tail==ALL
                    s.add_clause(cl);theory+=1;ok=False
            if not ok:continue
            its+=1;w=witness(sel)
            if w is None:
                print(name,"UNRESTRICTED INCOMPATIBLE CHOICE",[(u,types[i]) for u,i in enumerate(sel)],
                      "port permutation indexes sorted surviving neighbours, matched to sorted skeleton neighbours",
                      flush=True)
                return
            added=0
            for auto in autos:
                for flip in range(2):
                    cl=[]
                    for u,(v,p) in enumerate(auto):
                        q=tuple(swap[w[u][j]] if flip else w[u][j] for j in p)
                        t=supp(q)
                        if t!=ALL:cl.append(-atom(v,t))
                    key=tuple(sorted(cl))
                    if key not in blocked:
                        s.add_clause(cl);blocked.add(key);nc+=1;added+=1;arities[len(cl)]+=1
            assert added
            if its in (1,10,100,1000):
                print(name,"concrete choices",its,"boxes",nc,"arities",dict(arities),flush=True)
    print(name,"BUDGET, not exhausted; concrete solves",its,"boxes",nc,"theory clauses",theory,
          "arities",dict(arities),flush=True)

for name,g in [("K4",nx.complete_graph(4)),("prism",nx.circular_ladder_graph(3)),("Petersen",nx.petersen_graph())]:
    experiment(name,g,65)
```
