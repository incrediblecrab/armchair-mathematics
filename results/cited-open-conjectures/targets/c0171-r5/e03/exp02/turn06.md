```python
from math import isqrt, ceil
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Exact obstruction to ANY cheap center cover of a connected chord fan.
# Normalize all vertex/edge counts by k+2, where k=n-2r, and put s=1/(k+2).
# The objective is (F_H + 2 - 2W - k)/(k+2) + 1, F_H=n-2R.
# Thus a certified upper bound below 1 rules out a violating leaf layer.
T=10**7
@lru_cache(None)
def inv(i):
    a=isqrt(T*T//i)
    return F(a,T),F(a+(i*a*a!=T*T),T)

def diff(i,j):
    if i==j: return F(0)
    i,j=sorted((i,j))
    return (inv(i)[1]-inv(j)[0])**2

def test(D):
    # Choose an induced path on 2r-1 vertices as in the paper. Color 0=P,
    # 1=outside. A type is (actual degree, color). Degree-2 interiors of
    # subdivided rim arcs need only be counted on the outside.
    names=[]
    def var(name):
        names.append(name)
        return len(names)-1
    s=var("s")
    o2=var("outside degree two")
    types=[(i,x) for i in range(3,D+1) for x in (0,1)]
    N={u:var(("count",u)) for u in types}
    edges=[]
    for kind in ("chord","rim"):
        for j,u in enumerate(types):
            for v in types[j:]:
                edges.append((var((kind,u,v)),kind,u,v))
    for u in types:
        for x in (0,1):
            v=(2,x)
            edges.append((var(("sub",u,v)),"sub",u,v))

    rows=[]
    rhs=[]
    def row(terms,b=0,eq=False):
        a=defaultdict(int)
        for j,w in terms: a[j]+=w
        # Round coefficients DOWN, RHS UP: outer relaxation, x>=0.
        rows.append({j:int((w*T)//1) for j,w in a.items() if w})
        rhs.append(ceil(b*T))
        if eq: row(((j,-w) for j,w in a.items()),-b)
    outside=[(j,1) for (i,x),j in N.items() if x]+[(o2,1)]
    row(outside+[(s,1)],1,True)
    row([(s,D)],1)  # extend a D-star to a spanning tree
    row([(s,1),(N[D,0],-1),(N[D,1],-1)])
    chord=defaultdict(list)
    rim=defaultdict(list)
    pp=defaultdict(list)
    subs=[]
    oo=[]
    all_ch=[]
    for j,kind,u,v in edges:
        for a,b in ((u,v),(v,u)):
            (chord if kind=="chord" else rim)[a].append((j,1))
            if a[1]==b[1]==0: pp[a].append((j,1))
        if kind=="chord": all_ch.append((j,1))
        if kind=="sub": subs.append((j,F(1,2)))
        if u[1] and v[1]: oo.append((j,1))
    for u in types:
        i,x=u
        row(chord[u]+[(N[u],2-i)],eq=True)
        row(rim[u]+[(N[u],-2)],eq=True)
        if x==0: row(pp[u]+[(N[u],-2)])
    row(rim[2,1]+[(o2,-2)])
    # Exact induced-path edge count, dropping any unrepresented O--O
    # edges internal to subdivided arcs.
    row(all_ch+oo+[(s,1),(o2,-1)]+
        [(j,1-i) for (i,x),j in N.items() if x])
    a=[(N[3,x],1) for x in (0,1)]
    row(a,1)
    # A chord spanning tree has ell>=max(a,D-2) leaves. Attach interiors
    # of t subdivided arcs as pendant paths. If both possible attachment
    # ends are chord-tree leaves, choose a vertex cover of those rim
    # edges: runs on a proper subset of the rim need <=floor(ell/2).
    # Thus the final spanning tree has >=t+ell/2 leaves.
    row(subs+[(j,F(1,2)) for j,w in a],1)
    row(subs+[(s,F(D-2,2))],1)
    # For ANY choice of centers S, put every external neighbor in a star
    # forest rooted at S. Extend to a spanning tree, losing at most
    # 2(|S|-1) leaves during component merges. Thus
    # k >= |N(S)\S|-2|S|. This holds also for S empty.
    probs=[F(1,8),F(1,4),F(1,2),F(3,4),F(1)]
    for p in probs:
        # Sample vertices outside the induced path. Each degree-i vertex
        # on P has >=i-2 neighbors outside.
        row([(N[i,0],1-(1-p)**(i-2)) for i in range(3,D+1)]+
            [(j,-2*p) for j,w in outside]+[(s,2)],1)
    for cutoff in range(4,D+1):
        for p in (F(1,4),F(1,2),F(1)):
            # Sample terminals of degree >= cutoff. A lower-degree
            # vertex of degree i with b such neighbors is covered with
            # probability >= b*(1-(1-p)^i)/i by concavity in b.
            weights={i:(1-(1-p)**i)/i for i in range(2,cutoff)}
            terms=[(s,2)]+[(j,-2*p) for (i,x),j in N.items() if i>=cutoff]
            for j,kind,u,v in edges:
                i,z=sorted((u[0],v[0]))
                if i<cutoff<=z: terms.append((j,weights[i]))
            row(terms,1)

    n=len(names)
    obj=[0]*n
    W=(1-inv(2)[1]/2)*inv(D+1)[0]
    obj[s]=ceil((4-2*W)*T)
    for j,kind,u,v in edges: obj[j]=ceil(T*diff(u[0],v[0]))
    rr=[];cc=[];dd=[]
    for i,a0 in enumerate(rows):
        for j,w in a0.items(): rr.append(i);cc.append(j);dd.append(w/T)
    mat=coo_matrix((dd,(rr,cc)),shape=(len(rows),n)).tocsr()
    # Valid uniform variable bounds: p=1 in the outside-sampling row
    # bounds all on-P terminal counts together by 3. Outside count <=1.
    # At most 4D normalized terminal stubs, including all sub-arc ends.
    caps=[4*D]*n
    caps[s]=1
    caps[o2]=1
    for (i,x),j in N.items(): caps[j]=1 if x else 3
    lp=linprog(-np.array(obj)/T,A_ub=mat,b_ub=np.array(rhs)/T,
               bounds=[(0,c) for c in caps],method="highs")
    assert lp.success,lp.message
    # Only use the solver to propose nonnegative dual multipliers.
    # Rigorously bound every residual with the variable caps, using
    # Python integers; correctness does not depend on LP tolerances.
    y=[max(0,round(-float(v)*T)) for v in lp.ineqlin.marginals]
    residual=[v*T for v in obj]
    upper=sum(v*w for v,w in zip(y,rhs))
    for v,a0 in zip(y,rows):
        if v:
            for j,w in a0.items(): residual[j]-=v*w
    upper+=sum(max(0,v)*c for v,c in zip(residual,caps))
    margin=F(T*T-upper,2*T*T)
    print("D",D,"certified lower bound on augmented gap/(k+2), in millionths:",
          (margin*10**6)//1,flush=True)
    return margin
for D in (8,9,10,11,12,13,14,15,16,18,20,24,28,32):
    test(D)
```
