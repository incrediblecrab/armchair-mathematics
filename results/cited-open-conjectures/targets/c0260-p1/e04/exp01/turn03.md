```python
from itertools import combinations, permutations, product
from collections import Counter
import base64, zlib
import numpy as np
import networkx as nx
from pysat.solvers import Minisat22

# These 29 rooted representatives, with all port orders, cover every minimal
# relation from turn 2. A nonminimal relation contains a minimal one.
fragments = [
    ("C~",0),("E]Ug",0),("ElUg",0),("GXdIKc",1),("GXdIKc",2),
    ("GhdHKc",0),("IICMHIPi?",0),("IIEIHEPi?",3),("IJaGHDPa_",0),
    ("IJaGHDPa_",2),("IJaGHDPa_",6),("IMEIHC`aG",1),("IXEAIKWaG",0),
    ("IXEAIKWaG",1),("IYEIHCPaG",0),("K@MCID@CHOw_",1),("KGMCIC`CGow_",1),
    ("KHCKm?`OGOo`",0),("KJ_GIC`CkOO`",1),("KJ_GIC`CkOO`",2),
    ("KJ_GIC`CkOO`",6),("KJ_GIC`CkOO`",7),("KJ_GIC`CkOO`",8),
    ("KJ_KGC`SGQO`",0),("KJ_KGC`SGQO`",6),("KJ_KGC`SGQO`",7),
    ("KQScIC@CGPs_",1),("KQScIC@CGPs_",3),("KXCKADBD?Oo`",3)]
states = sorted({(q,sum(1<<(c-2) for c in p if c>=2))
                 for q in range(6) for p in combinations(set(range(6))-{q},2)})
D=len(states)
si = {s:i for i,s in enumerate(states)}
ren = []
for w,s in product(permutations(range(2)),permutations(range(2,6))):
    p=w+s
    ren.append([si[p[q],sum(1<<(p[c]-2) for c in range(2,6) if m>>(c-2)&1)]
                for q,m in states])
orb=np.full((D,D,D),-1,dtype=np.int16)
reps=[]
for a,b,c in product(range(D),repeat=3):
    if orb[a,b,c]<0:
        for p in ren:
            orb[p[a],p[b],p[c]]=len(reps)
        reps.append((a,b,c))
assert len(reps)==3140

def exact(code,r):
    h=nx.from_graph6_bytes(code.encode())
    n=len(h)
    ports=sorted(h[r])
    h.remove_node(r)
    h.add_edges_from((u,n+i) for i,u in enumerate(ports))
    e=sorted(tuple(sorted(t)) for t in h.edges())
    line=nx.line_graph(h)
    x=lambda i,c: 1+6*i+c
    cnf=[]
    for i,edge in enumerate(e):
        v=[x(i,c) for c in range(6)]
        cnf.append(v)
        cnf.extend([-u,-v] for u,v in combinations(v,2))
    edge_id={frozenset(t):i for i,t in enumerate(e)}
    for t in line:
        i=edge_id[frozenset(t)]
        for f,d in nx.single_source_shortest_path_length(line,t,cutoff=2).items():
            j=edge_id[frozenset(f)]
            if j>i:
                cnf.extend([-x(i,c),-x(j,c)] for c in range(0 if d==1 else 2,6))
    def z(i,l):
        return 6*len(e)+1+D*i+l
    for i,u in enumerate(ports):
        j=e.index((u,n+i))
        a,b=[k for k,t in enumerate(e) if u in t and k!=j]
        for l,(q,m) in enumerate(states):
            v=z(i,l)
            cnf.append([-v,x(j,q)])
            for c in range(2,6):
                if m>>(c-2)&1:
                    cnf.append([-v,x(a,c),x(b,c)])
                else:
                    cnf.extend(([-v,-x(a,c)],[-v,-x(b,c)]))
    with Minisat22(bootstrap_with=cnf) as sat:
        row=np.fromiter((sat.solve(assumptions=[z(0,a),z(1,b),z(2,c)])
                         for a,b,c in reps),dtype=bool,count=len(reps))
    return row[orb]

# A cap is an upper bound on the strong mask, not a purported exact signature.
# A common capped triple can be realized by each fragment independently.
subs=[[i for i,(p,b) in enumerate(states) if p==q and (b&m)==b] for q,m in states]
def capped(T):
    for axis in range(3):
        F=np.moveaxis(T,axis,0)
        T=np.moveaxis(np.stack([F[s].any(axis=0) for s in subs]),0,axis)
    return T
orders=list(permutations(range(3)))
universal=np.ones((D,D,D),bool)
minimum=set()
for code,r in fragments:
    E=exact(code,r)
    C=capped(E)
    for p in orders:
        universal &= C.transpose(p)
        minimum.add(np.packbits(E.transpose(p)[tuple(np.array(reps).T)]).tobytes())
assert len(minimum)==102
bare=np.zeros_like(universal)
for cols in permutations(range(6),3):
    ids=tuple(si[q,sum(1<<(s-2) for j,s in enumerate(cols) if j!=i and s>=2)]
              for i,q in enumerate(cols))
    bare[ids]=True
bare=capped(bare)
print("Common labeled capped triples:",universal.sum(),
      "also supporting an unreplaced vertex:",(universal&bare).sum())
print("Number of common capped triples by sorted pendant colors:",
      sorted(Counter(tuple(sorted(states[x][0] for x in t))
                     for t in zip(*np.where(universal))).items()))
b=np.packbits(universal[tuple(np.array(reps).T)],bitorder="little").tobytes()
print("Portable common-cap orbit row:",base64.b85encode(zlib.compress(b,9)).decode())

def host_solve(g,tables,domain):
    # A variable selects one (color,cap) for a directed half-edge.
    nb={v:sorted(g[v]) for v in g}
    halves=[(v,u) for v in sorted(g) for u in nb[v]]
    K=len(domain)
    pos={vu:i*K for i,vu in enumerate(halves)}
    def lits(v,u):
        return list(range(pos[v,u]+1,pos[v,u]+K+1))
    cnf=[]
    for v,u in halves:
        L=lits(v,u)
        cnf.append(L)
        cnf.extend([-x,-y] for x,y in combinations(L,2))
        R=lits(u,v)
        for i,k in enumerate(domain):
            q,m=states[k]
            cnf.append([-L[i]]+[R[j] for j,l in enumerate(domain)
                                if states[l][0]==q and not (states[l][1]&m)])
    for v in g:
        A,B,C=(lits(v,u) for u in nb[v])
        T=tables[v][np.ix_(domain,domain,domain)]
        if not T.any():
            return None
        for i,j in product(range(K),repeat=2):
            if not T[i,j].all():
                cnf.append([-A[i],-B[j]]+[C[k] for k in np.flatnonzero(T[i,j])])
    with Minisat22(bootstrap_with=cnf) as sat:
        if not sat.solve():
            return None
        model=set(x for x in sat.get_model() if x>0)
    ans={(v,u):domain[next(j for j,x in enumerate(lits(v,u)) if x in model)] for v,u in halves}
    for v in g:
        assert tables[v][tuple(ans[v,u] for u in nb[v])]
        for u in nb[v]:
            q,m=states[ans[v,u]]
            p,b=states[ans[u,v]]
            assert p==q and not (b&m)
    return [[states[ans[v,u]] for u in nb[v]] for v in sorted(g)]

domains=[
    ("all joins 0, two-bit caps",[i for i,(q,m) in enumerate(states) if q==0 and m.bit_count()==2]),
    ("ordinary joins, two-bit caps",[i for i,(q,m) in enumerate(states) if q<2 and m.bit_count()==2]),
    ("ordinary joins",[i for i,(q,m) in enumerate(states) if q<2]),
    ("unrestricted",list(range(D)))]
for name,g in (("K4",nx.complete_graph(4)),("Petersen",nx.petersen_graph())):
    for label,T in (("fragments",universal),("bare or fragment independently",universal&bare)):
        for mode,domain in domains:
            ans=host_solve(g,{v:T for v in g},domain)
            if ans is not None:
                print(name,label,mode,"SAT; rows by vertex, ports by increasing neighbor:",ans,flush=True)
                break
        else:
            print(name,label,"no uniform cap certificate (not a counterexample)",flush=True)
```
