```python
from pathlib import Path
import sys
work = Path("/tmp/ico_turns_4c5s2a_h")
sys.path.insert(0, str(work))
import splitlab as s

src = r'''
import itertools as it, math
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.card import CardEnc, ITotalizer
import splitlab as s

def min_stretches(r):
    m, ts = s.master()
    with m, ts, ITotalizer(lits=list(range(1,31)), ubound=15, top_id=ts.top_id) as te:
        m.append_formula(te.cnf.clauses)
        m.append_formula(CardEnc.atleast(list(range(31,91)), bound=r, top_id=te.top_id).clauses)
        for d in range(16):
            if m.solve(assumptions=[-ts.rhs[r],-te.rhs[d]]):
                A={i for i in m.get_model() if 1<=i<=90}
                assert len([i for i in A if i<=30])==d and len(A)==r+d
                assert all(A&H for H in s.hits)
                return d,A
        raise AssertionError("no repair in search range")

def build(A):
    B,st=s.describe(A)
    nt=12+len(B)
    port={(v,u):v for v in s.G for u in s.G[v]}
    for j,(v,a,b) in enumerate(B,12):
        port[v,a]=port[v,b]=j
    paths=[(port[u,v],port[v,u],s.L[i]+2*(i in st)) for i,(u,v) in enumerate(s.E)]
    paths += [(v,j,2) for j,(v,a,b) in enumerate(B,12)]
    n=nt; G=nx.Graph(); P=[]
    for u,v,h in paths:
        I=tuple(range(n,n+h-1)); n+=len(I)
        nx.add_path(G,(u,*I,v)); P.append((u,v,I))
    assert len(G)==n and nx.check_planarity(G)[0]
    return G,nt,P

def og(G):
    D=nx.Graph()
    for u,v in G.edges:
        for i in (0,1): D.add_edge((u,i),(v,1-i))
    return min(nx.shortest_path_length(D,(v,0),(v,1)) for v in G)

def scale(xs):
    fs=[Fraction(float(x)).limit_denominator(100000) for x in xs]
    den=math.lcm(*(x.denominator for x in fs))
    return den,[int(x*den) for x in fs]

def price(A,verbose=False):
    G,nt,P=build(A)
    n=len(G); nv=n
    masks=np.arange(1<<nt,dtype=np.int32)
    for u,v,I in P:
        if not I: masks=masks[(((masks>>u)&(masks>>v))&1)==0]
    # w on every individual vertex; t on a private path for each pair of endpoint states.
    # An interior set contributes its weight at most t. Each admissible terminal
    # assignment contributes its own weight plus its corresponding t's at most one.
    rows=[]; rhs=[]; paths=[]
    for u,v,I in P:
        if not I: continue
        states=[]
        for z in range(4):
            choices=[]
            for b in range(1<<len(I)):
                if b&(b<<1) or ((z&1) and (b&1)) or ((z&2) and (b>>(len(I)-1))): continue
                choices.append(b)
            maximal=[b for b in choices if not any((b|(1<<i)) in choices for i in range(len(I)) if not (b>>i)&1)]
            sets=[tuple(I[i] for i in range(len(I)) if (b>>i)&1) for b in maximal]
            t=None
            if sets!=[()]:
                t=nv; nv+=1
                for J in sets:
                    rows.append([(w,1) for w in J]+[(t,-1)]); rhs.append(0)
            states.append((t,sets))
        paths.append((u,v,states))
    for bm in masks.tolist():
        row=[(v,1) for v in range(nt) if (bm>>v)&1]
        for u,v,S in paths:
            t=S[((bm>>u)&1)+2*((bm>>v)&1)][0]
            if t is not None: row.append((t,1))
        rows.append(row); rhs.append(1)
    ri=[];ci=[];da=[]
    for i,row in enumerate(rows):
        for j,c in row: ri.append(i);ci.append(j);da.append(c)
    M=coo_matrix((da,(ri,ci)),shape=(len(rows),nv)).tocsr()
    res=linprog([-1]*n+[0]*(nv-n),A_ub=M,b_ub=rhs,bounds=(0,None),method='highs-ds')
    assert res.success,res.message
    # Exact lower certificate: maximize integer independent weight, with the
    # interiors optimized independently conditional on every admissible mask.
    _,w=scale(res.x[:n])
    assert min(w)>=0
    values=[(u,v,[max(sum(w[i] for i in J) for J in sets) for _,sets in S]) for u,v,S in paths]
    def iw(b):
        return (sum(w[v] for v in range(nt) if (b>>v)&1)
                +sum(V[((b>>u)&1)+2*((b>>v)&1)] for u,v,V in values))
    W=sum(w); alpha=max(map(iw,masks.tolist()))
    # Exact matching upper certificate for the unrestricted dual: a
    # nonnegative integer combination of its inequalities majorizes D*sum(w_v).
    D,y=scale(-res.ineqlin.marginals)
    assert min(y)>=0
    lhs=[0]*nv
    for i,k in enumerate(y):
        if k:
            for j,c in rows[i]: lhs[j]+=k*c
    assert all(a>=D for a in lhs[:n]) and min(lhs[n:],default=0)>=0
    ub=Fraction(sum(k*b for k,b in zip(y,rhs)),D)
    assert ub==Fraction(W,alpha),(ub,W,alpha)
    result=(n,G.number_of_edges(),og(G),W,alpha,str(ub),3*W-7*alpha)
    if verbose:
        print("actions",s.describe(A),"n,m,og,W,A,chi,gap",result,
              "positive weights",[(i,z) for i,z in enumerate(w) if z],
              "upper multiplier denominator / support",D,sum(k>0 for k in y),flush=True)
    return result
'''
(work/"splitprice.py").write_text(src)
import splitprice as p
import json
certs=[json.loads(line) for line in (work/"certs.jsonl").read_text().splitlines()]
m,t=s.master()
with m,t:
    for U,x,y in certs:
        assert s.check(set(U),x,y)
        m.add_clause([-i for i in U])
    assert not m.solve(assumptions=[-t.rhs[4]])
print("rechecked covering supports:",len(certs),flush=True)
reps=[]
for r in range(1,5):
    d,A=p.min_stretches(r)
    print("minimum number of residual stretches at exactly",r,"splits:",d,flush=True)
    reps.append(sorted(A))
    p.price(A,True)
(work/"min_examples.json").write_text(json.dumps(reps))
```
