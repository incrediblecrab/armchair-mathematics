```python
# Extract a vertex-weight certificate on the actual worst three-lens graph.
import itertools as it
import math
from fractions import Fraction as F
from functools import lru_cache
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix

E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
P = list(map(int,"432434111134112233132212414344"))
H = list(map(int,"332111344344331323434123411142"))
face = [5,7,10]
offsets = [6,0,0]
pent = [3,27,24,26,4]
C = [0,8,9,7,11]
pos = [0,1,4,5,6]
side = sorted(set(range(30))-{2,23})
R = [r for r in range(512) if not r & (((r<<1)&511)|(r>>8))]
def bit(m,i): return (m>>i)&1
def pat(m,places): return sum(bit(m,i)<<j for j,i in enumerate(places))

graph = nx.Graph()
wvar = {}
varcount = 0
rows,cols,vals,rhs = [],[],[],[]
transitions = []
def new():
    global varcount
    varcount += 1
    return varcount-1
def weight(name):
    if name not in wvar: wvar[name] = new()
    return wvar[name]
def price(dest, terms):
    terms = tuple(terms)
    assert len(set(terms))==len(terms)
    j = len(rhs)
    rhs.append(16 if dest is None else 0)
    rows.extend([j]*len(terms)); cols.extend(terms); vals.extend([1]*len(terms))
    if dest is not None:
        rows.append(j); cols.append(dest); vals.append(-1)
    transitions.append((dest,terms))

def path(tag,e,L,u,v):
    names = [f"{tag}.e{e}.{L}.{i}" for i in range(1,L)]
    nx.add_path(graph,[u]+names+[v])
    wi = [weight(x) for x in names]
    table = []
    for state in range(4):  # bit 0 selects u, bit 1 selects v
        allowed = (1<<len(wi))-1
        if wi and state&1: allowed &= ~1
        if wi and state&2: allowed &= ~(1<<(len(wi)-1))
        choices = [m for m in range(1<<len(wi)) if not (m & ~allowed or m & (m<<1))]
        maximal = [m for m in choices if not (allowed & ~(m|(m<<1)|(m>>1)))]
        if maximal==[0]:
            table.append(None)
        else:
            a = new()
            for m in maximal: price(a,[wi[k] for k in range(len(wi)) if bit(m,k)])
            table.append(a)
    return table

def branches(tag,es,p,vnames):
    out=[]
    for e in es:
        u,v=E[e]
        for L in (2*p[e],9-2*p[e]):
            out.append((u,v,path(tag,e,L,vnames[u],vnames[v])))
    return out
def corechoices(m,branches):
    for u,v,table in branches:
        a=table[bit(m,u)+2*bit(m,v)]
        if a is not None: yield a
def masks(es,p):
    return [m for m in range(4096)
            if all(p[e]!=4 or not(bit(m,E[e][0]) and bit(m,E[e][1])) for e in es)]

hostnames=[f"h.v{v}" for v in range(12)]
hostbranches=branches("h",sorted(set(range(30))-set(face)),H,hostnames)
diskprices=[]
for k,(e,i) in enumerate(zip(face,offsets)):
    u,v=E[e]; dist=min(2*H[e],9-2*H[e]); j=(i+dist)%9
    tag=f"d{k}"
    rn=[f"{tag}.r{a}" for a in range(9)]
    rn[i],rn[j]=hostnames[u],hostnames[v]
    nx.add_cycle(graph,rn)
    vn=[rn[pos[C.index(v)]] if v in C else f"{tag}.v{v}" for v in range(12)]
    # An omitted complementary branch on a cut edge maps to the
    # equal-length arc of the rim, so its presence cannot change chi_f.
    br=branches(tag,sorted(set(side)-set(pent)),P,vn)
    f={}
    for m in masks(side,P):
        s=pat(m,C)
        if s not in f: f[s]=new()
        price(f[s],[weight(vn[v]) for v in range(12) if v not in C and bit(m,v)]
                    +list(corechoices(m,br)))
    g={}
    for r in R:
        s=pat(r,pos)
        if s not in f: continue
        a=bit(r,i)+2*bit(r,j)
        if a not in g: g[a]=new()
        price(g[a],[f[s]]+[weight(rn[l]) for l in range(9) if l not in (i,j) and bit(r,l)])
    diskprices.append(g)
for m in masks(range(30),H):
    states=[bit(m,E[e][0])+2*bit(m,E[e][1]) for e in face]
    if all(s in g for s,g in zip(states,diskprices)):
        price(None,[weight(hostnames[v]) for v in range(12) if bit(m,v)]
                    +list(corechoices(m,hostbranches))+[g[s] for s,g in zip(states,diskprices)])
assert set(wvar)==set(graph)
double=nx.Graph()
double.add_edges_from(((u,t),(v,1-t)) for u,v in graph.edges for t in (0,1))
og=min(nx.shortest_path_length(double,(v,0),(v,1)) for v in graph)
print("n,m,planar,odd girth:",len(graph),graph.number_of_edges(),nx.check_planarity(graph)[0],og,
      "host terminal pairs:",[E[e] for e in face],flush=True)

A=coo_matrix((vals,(rows,cols)),shape=(len(rhs),varcount)).tocsr()
W=np.zeros(varcount,dtype=int); W[list(wvar.values())]=1
c=np.zeros(varcount)
rng=np.random.default_rng(16)
c[list(wvar.values())]=rng.integers(1,1000,len(wvar))
for cap in (1,None):
    bounds=[(0,cap if W[i] else None) for i in range(varcount)]
    z=linprog(c,A_ub=A,b_ub=rhs,A_eq=csr_matrix(W.reshape(1,-1)),b_eq=[37],
              bounds=bounds,method="highs-ds")
    print("weight cap",cap,"solver status",z.status,flush=True)
    if z.success: break
assert z.success
w={v:F(float(z.x[i])).limit_denominator(100000) for v,i in wvar.items() if z.x[i]>1e-9}
D=math.lcm(*(x.denominator for x in w.values()))
w={v:int(x*D) for v,x in w.items()}
gcd=math.gcd(*w.values()); w={v:x//gcd for v,x in w.items()}
av=[0]*varcount
for v,x in w.items(): av[wvar[v]]=x
alpha=0
for dest,terms in transitions:
    value=sum(av[i] for i in terms)
    if dest is None: alpha=max(alpha,value)
    else: av[dest]=max(av[dest],value)
print("exact conditional price: support,W,A,ratio=",len(w),sum(w.values()),alpha,
      str(F(sum(w.values()),alpha)),flush=True)
assert 16*sum(w.values())==37*alpha
print("positive weights, naming path ends in increasing core vertex order:",sorted(w.items()),flush=True)
if len(w)<=100:
    vs=sorted(w); n=len(vs); wt=[w[v] for v in vs]
    nb=[sum(1<<i for i,v in enumerate(vs) if graph.has_edge(u,v)) for u in vs]
    @lru_cache(None)
    def mwis(m):
        if not m: return 0
        vv=[i for i in range(n) if bit(m,i)]
        i=max(vv,key=lambda v:(nb[v]&m).bit_count())
        if not (m&nb[i]): return sum(wt[v] for v in vv)
        rest=m^(1<<i)
        return max(mwis(rest),wt[i]+mwis(rest&~nb[i]))
    independent=mwis((1<<n)-1)
    print("independent induced-support MWIS recursion:",independent,flush=True)
    assert independent==alpha
```
