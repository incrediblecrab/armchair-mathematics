```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
import networkx as nx

# Realize the exact W minimizer for the weakest rank-71 profile, rather
# than mistaking an extremal profile bound for an actual radius.
G = nx.Graph()
for j in range(118):
    i = j//10 if j<100 else 10+(j-100)//9
    G.add_edge(i,12+j%46)
for j in range(26,46,2):
    G.add_edge(12+j,12+j+1)
G.add_edges_from([(10,58),(11,59)])
assert nx.is_connected(G)
ecc = {v:max(nx.single_source_shortest_path_length(G,v).values()) for v in G}
print("rank-71 W minimizer: n,m,r,eccentricity multiplicities,edge types",
      len(G),G.number_of_edges(),min(ecc.values()),sorted(Counter(ecc.values()).items()),
      sorted(Counter(tuple(sorted((G.degree(i),G.degree(j)))) for i,j in G.edges).items()),
      flush=True)

# Rank-independent local certification. Compress the separation oracle:
# for fixed final degrees d,e each endpoint independently maximizes its
# oriented charge over its (c,b,a) rows. This checks every possible pair,
# not a sample, without building the quartic matrix of row pairs.
U,M=10**8,10**6
@lru_cache(None)
def root(d): return isqrt(U*U//d)
@lru_cache(None)
def credit(a,x,y,gain2):
    x,y=F(x),F(y)
    av=(1-(1-y)**(a+1))/((a+1)*y) if y else F(1)
    q=((1-x)*(1-(1-y)**a)*(1+F(gain2,2))-2*x*av)/a
    return U*q.numerator//q.denominator
def test(D,deadline):
    rows=sorted(((c,b,a) for c in range(2,D+1) for b in (0,1)
                 if 3<=c+b<=D for a in range(c+1)),key=lambda t:(t[0]+t[1],t))
    c,b,a=np.array(rows,dtype=np.int64).T
    d=c+b
    iso=np.flatnonzero(a==0)
    active=np.flatnonzero(a>0)
    starts=np.searchsorted(d[active],np.arange(3,D+1))
    degs=np.arange(3,D+1)
    divides=np.maximum(1,a)
    cap=(c-a)*(U//2)
    extra=cap+b*U
    outside=np.maximum(0,extra-2*U)
    gain2=np.clip((extra-U)//(U//2),0,2)
    rv=np.array([root(int(j)) for j in d])
    non=((c-a)*(root(2)+1-rv)**2+b*(U-rv)**2+U-1)//U
    r2=a*(U//d)+2*((c-a)*np.array([root(int(2*j)) for j in d])+b*rv)
    pi=(U+a)//(a+1)
    modes=[]; th=[]; low=[]; high=[]; iz=[]
    def add(name,j,l,h,z):
        modes.append(name);th.append(j);low.append(l);high.append(h);iz.append(z)
    # Use only rank-independent bounds. All omitted global constants
    # are subtracted and nonnegative.
    def plain(name,val):
        q=(val+divides-1)//divides
        add(name,D+1,q,q,val)
    wlo=np.where(a<3,U*a//(a+1),U)
    plain("component H",non-cap+U-b*U-wlo)
    plain("component radius",2*U-wlo-r2)
    thresholds=sorted(set(j for j in (4,5,6,7,8,9,10,12,14,16,18,20,24,28,32,40,48,64,80,96,D) if 4<=j<=D))
    specs=[(D+1,F(1,5),F(1,5)),(D+1,F(1,4),F(1,4))]
    for j in thresholds:
        for x,y in ((F(1,5),F(2,3)),(F(0),F(1)),(F(1,8),F(7,8))):
            specs.append((j,x,y))
    for j,x0,x1 in specs:
        if monotonic()>deadline: return ("time limit",)
        side=d>=j
        def extended(x):
            return (x.numerator*extra+(x.denominator-x.numerator)*outside)//x.denominator
        eh=np.where(a==0,outside,np.where(side,extended(x1),extended(x0)))
        arr=[non-eh, U+cap-r2, U+pi-r2, non-cap-b*U+pi]
        for mode,base in enumerate(arr):
            by=[]
            for y in (x0,x1):
                vals=[]
                for x in (x0,x1):
                    table=np.array([[credit(t,x,y,g if mode==0 else 0) if t else 0
                                     for g in range(3)] for t in range(D+1)],dtype=np.int64)
                    vals.append(table[a,gain2])
                by.append((base+divides-1)//divides-np.where(side,vals[1],vals[0]))
            add((j,str(x0),str(x1),("leaf","radius C","radius p","protected")[mode]),
                j,*by,base)
    low,high,iz,th=map(np.asarray,(low,high,iz,th))
    nc=len(modes)
    rv=np.array([root(j) for j in range(3,D+1)])
    pc=((abs(rv[:,None]-rv)+1)**2+U-1)//U
    np.fill_diagonal(pc,0)
    def fullrow(i,j):
        if j<0: return iz[:,i]
        return (np.where(d[j]>=th,high[:,i],low[:,i])+
                np.where(d[i]>=th,high[:,j],low[:,j])+pc[d[i]-3,d[j]-3])
    selected={(int(i),-1) for i in iso}
    # Symmetric pairs sorted by ROW index, including repeated types.
    for i in active:
        if a[i] in (1,3,c[i]) and (d[i]<=12 or d[i] in (D, D//2)):
            selected.add((int(i),int(i)))
            selected.add(tuple(sorted((int(active[0]),int(i)))))
    for it in range(120):
        if monotonic()>deadline: return ("time limit",it)
        A=np.array([fullrow(i,j) for i,j in sorted(selected)])/U
        sol=linprog([0.]*nc+[1.],A_ub=np.column_stack((A,-np.ones(len(A)))),
                    b_ub=np.zeros(len(A)),A_eq=[[1.]*nc+[0.]],b_eq=[1.],
                    bounds=[(0,1)]*nc+[(None,None)],method="highs")
        if not sol.success: return ("search failed",sol.message)
        coef=np.clip(np.rint(M*sol.x[:nc]).astype(np.int64),0,M)
        coef[coef.argmax()]+=M-int(coef.sum())
        assert np.min(coef)>=0 and coef.sum()==M
        col=np.flatnonzero(coef); ws=coef[col]
        q=ws@low[col]
        oriented=np.empty_like(pc)
        args=np.empty_like(pc)
        # Per edge the objective is q_i(d_j)+q_j(d_i)+pair_defect.
        changes={}
        for t in np.unique(th[col]):
            cc=col[th[col]==t]
            changes[t]=coef[cc]@(high[cc]-low[cc])
        for h,e in enumerate(degs):
            if e in changes: q=q+changes[e]
            v=q[active]
            mx=np.maximum.reduceat(v,starts)
            oriented[:,h]=mx
            att=np.flatnonzero(v==mx[d[active]-3])
            args[:,h]=active[att[np.searchsorted(d[active[att]],degs)]]
        costs=oriented+oriented.T+M*pc
        isocharge=ws@iz[np.ix_(col,iso)]
        wr=max(int(costs.max()),int(isocharge.max()))
        if wr<=0:
            i,j=np.unravel_index(costs.argmax(),costs.shape)
            worst=(rows[args[i,j]],rows[args[j,i]]) if wr==costs.max() else ("isolate",rows[iso[isocharge.argmax()]])
            # Independent verification of the extremal inequality.
            assert int(fullrow(args[i,j],args[j,i])@coef)==costs[i,j]
            return ("CERTIFIED",str(F(wr,U*M)),worst,
                    len(active)*(len(active)+1)//2,len(iso),it+1,
                    [(modes[i],int(coef[i])) for i in col])
        order=np.argsort(costs.ravel())[::-1]
        new=set()
        for ix in order:
            i,j=divmod(int(ix),D-2)
            if costs[i,j]<=0: break
            key=tuple(sorted((int(args[i,j]),int(args[j,i]))))
            if key not in selected: new.add(key)
            if len(new)>=100: break
        if not new: return ("not certified",str(F(wr,U*M)),it+1)
        selected.update(new)
    return ("iteration limit",)

start=monotonic()
for D in (40,64,96,128,160):
    r=test(D,start+235)
    print("unbounded rank, maximum degree <=",D,r,"seconds",round(monotonic()-start,2),flush=True)
    if r[0]!="CERTIFIED": break
```
