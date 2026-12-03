```python
import itertools as it
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def a(i): return 1+i%5
def b(i): return 6+i%5
E = [(0,a(i)) for i in range(5)] + [(a(i),a(i+1)) for i in range(5)] + [(11,b(i)) for i in range(5)] + [(b(i),b(i+1)) for i in range(5)] + [(a(i),b(i)) for i in range(5)] + [(a(i+1),b(i)) for i in range(5)]
G = nx.Graph(E)
idx = {tuple(sorted(e)):i for i,e in enumerate(E)}
def eid(u,v): return idx[tuple(sorted((u,v)))]
P = np.array([[eid(p[u],p[v]) for u,v in E] for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
assert len(P)==120 and nx.check_planarity(G)[0]
faces = [(u,v,w) for u,v,w in it.combinations(range(12),3) if G.has_edge(u,v) and G.has_edge(u,w) and G.has_edge(v,w)]
F = np.array([[eid(u,v),eid(u,w),eid(v,w)] for u,v,w in faces])
assert len(F)==20 and np.all(np.bincount(F.ravel())==2)

def short_cycles(g):
    out=[]
    def visit(s,path):
        u=path[-1]
        if len(path)>=3 and path[1]<u and G.has_edge(u,s):
            out.append([eid(path[i-1],v) for i,v in enumerate(path)])
        if len(path)<g-1:
            for v in G[u]:
                if v>s and v not in path: visit(s,path+[v])
    for s in G: visit(s,[s])
    return out

def reps(k):
    g=2*k+3
    stars=defaultdict(list)
    for t in it.product(range(1,g-1),repeat=5):
        if all(t[i-1]+t[i]<g for i in range(5)): stars[sum(t)].append(t)
    seen=set()
    short=short_cycles(g)
    n=eligible=0
    for ts in stars.values():
        for top in ts:
            # One representative at the top pole for the dihedral action.
            orbit={z[i:]+z[:i] for z in (top,top[::-1]) for i in range(5)}
            if top!=min(orbit): continue
            t=np.array(top)
            tp=t+np.roll(t,-1)
            for bot in ts:
                b0=np.array(bot)
                bp=b0+np.roll(b0,-1)
                pref=np.r_[0,np.cumsum((bp-tp)[:4])]
                for x0 in range(1-min(pref),1+min(tp-1-pref)):
                    x=x0+pref
                    L=np.r_[t,g-tp,b0,g-bp,x,tp-x].astype(np.uint8)
                    key=L.tobytes()
                    if key in seen: continue
                    keys={r.tobytes() for r in L[P]}
                    seen.update(keys)
                    n+=1
                    assert np.all(L[F].sum(axis=1)==g)
                    if any((z:=int(L[c].sum()))%2 and z<g for c in short): continue
                    eligible+=len(keys)
                    yield L,len(keys)
    print("k, labeled, orbits, eligible labeled:",k,len(seen),n,eligible,flush=True)

masks=np.arange(4096)
V=((masks[None,:]>>np.arange(12)[:,None])&1).astype(np.int8)
T=np.stack([V[u]*V[v] for u,v in E])
EQ=np.vstack((np.ones(4096,dtype=np.int8),V))

def integers(vals):
    fs=[Fraction(float(z)).limit_denominator(1000000) for z in vals]
    den=lcm(*(x.denominator for x in fs))
    ns=[int(x*den) for x in fs]
    dt=object if max([den]+list(map(abs,ns)))*10000 >= 2**62 else np.int64
    return np.array(ns,dtype=dt),den

def optimum(L,k):
    L=L.astype(int)
    cols=np.flatnonzero(~T[L==1].any(axis=0))
    keep=L!=1
    r=L[keep]//2
    even=L[keep]%2==0
    # Unit terminal demand, total palette 2+h, overlap t:
    # even path: 1-t <= r*h; odd path: t <= r*h.
    A=np.column_stack((EQ[:,cols],[-1]+[0]*12))
    B=np.column_stack((T[keep][:,cols]*np.where(even,-1,1)[:,None],-r))
    rhs=np.array([2]+[1]*12)
    ub=-even.astype(int)
    c=np.zeros(len(cols)+1,dtype=int); c[-1]=1
    sol=linprog(c,A_ub=B,b_ub=ub,A_eq=A,b_eq=rhs,method="highs-ds")
    assert sol.success,sol.message
    nz=np.flatnonzero(sol.x>1e-10)
    xn,xd=integers(sol.x[nz])
    assert (xn>=0).all() and (A[:,nz]@xn==rhs*xd).all() and (B[:,nz]@xn<=ub*xd).all()
    assert nz[-1]==len(cols)
    h=Fraction(int(xn[-1]),xd)
    yz,dd=integers(np.r_[sol.eqlin.marginals,sol.ineqlin.marginals])
    y,z=yz[:13],yz[13:]
    assert (z<=0).all() and (y@A+z@B<=c*dd).all()
    assert Fraction(int(y@rhs+z@ub),dd)==h
    if k*h<=1:
        j=cols[nz[:-1]]
        mass=k*xn[:-1]
        q=2*k+1
        empty=q*xd-int(mass.sum())
        assert empty>=0 and int(mass.sum())+empty==q*xd
        assert (V[:,j]@mass==k*xd).all()
        d=2*(k*xd-T[:,j]@mass)
        assert np.where(L%2==0,d<=L*xd,d>=(q-L)*xd).all()
    return 2+h

hist=Counter()
labeled=Counter()
best=Fraction(0)
for i,(row,m) in enumerate(reps(2)):
    v=optimum(row,2)
    hist[v]+=1
    labeled[v]+=m
    if v>best:
        best=v; example=row.tolist()
    if v>Fraction(5,2):
        print("strict violation",v,row.tolist(),flush=True)
        break
    if i%100==99: print("exact optima checked:",i+1,flush=True)
print("chi_f : (orbits, labeled)",[(str(x),hist[x],labeled[x]) for x in sorted(hist)])
print("maximum example",str(best),example)
```
