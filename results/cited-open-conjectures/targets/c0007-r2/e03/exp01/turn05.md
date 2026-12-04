```python
from itertools import combinations as C
from math import comb, floor
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from time import monotonic

t0=monotonic()
def redfloor(n):
    return comb(n-4,2) if n>=6 else 0
def subsets(x):
    y=x
    while y:
        yield y
        y=(y-1)&x
def cliques(adj):
    good={0}
    for x in range(1,1<<len(adj)):
        u=x&-x
        if x^u in good and not (x^u)&~adj[u.bit_length()-1]:
            good.add(x)
    return good
atlas={i:[] for i in range(8)}
for g in nx.graph_atlas_g():
    h=tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
    if all(sum((h[i]&S).bit_count() for i in range(len(h)) if S>>i&1)//2
           >=redfloor(1+S.bit_count()) for S in range(1<<len(h))):
        atlas[len(h)].append(h)

# LP variables count vertices of the core with a specified RED signature
# into H. Each upper bound below is a necessary integer inequality.
# No floating-point infeasibility is used: a candidate dual is rounded
# to nonnegative rationals and its worst column error is allowed for.
maxord={1:0,2:5,3:12,4:18}
def sig_bound(k,d,H):
    s=len(H)
    allb=(1<<s)-1
    cr=cliques(H)
    if any(S.bit_count()>=k for S in cr):
        return None
    cb=cliques([allb^h^(1<<i) for i,h in enumerate(H)])
    pats=[P for P in range(1<<s)
          if not any(S.bit_count()==k-1 and P&S==S for S in cr)]
    cond=[]
    for S in sorted(cr-{0}):
        bit=S.bit_count()
        hh=sum(H[i]&S==S for i in range(s))
        cap=(d if bit==1 else maxord[k-bit])-hh
        cond.append(([int(P&S==S) for P in pats],cap))
    # Common blue core vertices of an outside blue clique cannot contain
    # either a red K_(k-1) or an unordered blue K_(6-|S|).
    # In particular the 2-colour bounds used here are R(3,3)=6,
    # R(4,3)=9, and R(r,2)=r; no ordered assumption is made here.
    for S in sorted(cb-{0}):
        w=S.bit_count()
        if w<3: continue
        cap=({3:(5 if k==4 else 8),4:k-2,5:0})[w]
        cond.append(([int(P&S==0) for P in pats],cap))
    M=np.array([row for row,b in cond], dtype=int)
    rhs=np.array([b for row,b in cond], dtype=int)
    obj=np.array([P.bit_count() for P in pats],dtype=int)
    res=linprog(-obj,A_ub=M,b_ub=rhs,A_eq=[np.ones(len(pats))],b_eq=[d],
                bounds=(0,None),method='highs')
    if not res.success:
        # Trivial bound, safe even without an LP infeasibility certificate.
        return s*d
    dual=[max(Q(0),Q(float(-x)).limit_denominator(10000)) for x in res.ineqlin.marginals]
    nz=[(i,x) for i,x in enumerate(dual) if x]
    eq=max(Q(int(obj[j]))-sum(x*int(M[i,j]) for i,x in nz) for j in range(len(pats)))
    U=d*eq+sum(x*int(rhs[i]) for i,x in nz)
    return floor(U)

def analyze(n,k,d,cu,target):
    hdist=Counter()
    records=[]
    s=n-1-d
    for H in atlas[s]:
        cross=sig_bound(k,d,H)
        if cross is None: continue
        eh=sum(x.bit_count() for x in H)//2
        # Core degrees give 2a+d+cross <= d^2 for a core with a red edges.
        def upper(a):
            return min(n*d//2,d+a+eh+min(cross,d*d-d-2*a))
        ok=[a for a in range(redfloor(d),cu+1) if upper(a)>=target]
        hdist[max(upper(a) for a in range(redfloor(d),cu+1))]+=1
        if ok:
            records.append((min(ok),eh,H,cross))
    print("n,k,d",n,k,d,"core ceiling",cu,"target",target,
          "H types by upper bound",sorted(hdist.items()),
          "surviving types by necessary minimum core edges",
          sorted(Counter(a for a,_,_,_ in records).items()),flush=True)
    return records, max(hdist)
upper4={}
for n,target in ((17,87),(18,92)):
    ceilings=[]
    for d in range((2*target+n-1)//n,13):
        cu=min(5*d//2,29 if d==12 else 100)
        rr,ub=analyze(n,4,d,cu,target)
        ceilings.append(ub)
        print("  viable outsider red degree sequences:",
              sorted(Counter(tuple(sorted(h.bit_count() for h in H)) for a,e,H,c in rr).items()),flush=True)
    upper4[n]=max(ceilings+[target-1])
for d in (17,18):
    analyze(25,5,d,upper4[d],210)

# Inspect the unordered 12-vertex kernels whose ordered catalogue was certified.
from pysat.solvers import Solver
from hashlib import sha256
V=range(12)
es=list(C(V,2)); I={e:i+1 for i,e in enumerate(es)}
F=[[-I[e] for e in C(q,2)] for q in C(V,3)]
F += [[I[a,f],I[b,f],I[b,e],I[c,e],I[c,d]] for a,b,c,d,e,f in C(V,6)]
cat=[]
with Solver(name='g4',bootstrap_with=F) as s:
    while s.solve():
        pos=set(s.get_model())
        m=sum(1<<i for i in range(66) if i+1 in pos)
        cat.append(m)
        s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(66)])
assert sha256(b''.join(m.to_bytes(9,'little') for m in sorted(cat))).hexdigest()=='be60421eec8f150935468ab35028216937105a3d56a97c9d44ffae62aa989c06'
classes=[]
for m in sorted(cat):
    g=nx.Graph();g.add_nodes_from(V);g.add_edges_from(e for i,e in enumerate(es) if m>>i&1)
    ds=tuple(sorted(dict(g.degree()).values()))
    for rec in classes:
        if ds==rec[0] and nx.is_isomorphic(rec[1],g):
            rec[3]+=1; break
    else:
        classes.append([ds,g,m,1])
print("unordered 12-kernels (mask of ordered representative, edges, #ordered masks):",
      [(hex(m),g.number_of_edges(),num) for ds,g,m,num in classes],flush=True)
print("elapsed",round(monotonic()-t0,2),flush=True)
```
