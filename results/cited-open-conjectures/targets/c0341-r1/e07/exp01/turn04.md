```python
import time, itertools as it
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog

start=time.monotonic()
k,g,q=3,9,7
a=lambda i:1+i%5
b=lambda i:6+i%5
E=[(0,a(i)) for i in range(5)]+[(a(i),a(i+1)) for i in range(5)]+[(11,b(i)) for i in range(5)]+[(b(i),b(i+1)) for i in range(5)]+[(a(i),b(i)) for i in range(5)]+[(a(i+1),b(i)) for i in range(5)]
G=nx.Graph(E)
idx={tuple(sorted(e)):i for i,e in enumerate(E)}
def eid(u,v): return idx[tuple(sorted((u,v)))]
P=np.array([[eid(p[u],p[v]) for u,v in E] for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
F=np.array([[eid(u,v),eid(v,w),eid(w,u)] for u,v,w in it.combinations(range(12),3) if G.has_edge(u,v) and G.has_edge(v,w) and G.has_edge(w,u)])
assert nx.check_planarity(G)[0] and len(P)==120 and len(F)==20 and np.all(np.bincount(F.ravel())==2)

def enumerate_rows():
    stars=defaultdict(list)
    for t in it.product(range(1,g-1),repeat=5):
        if all(t[i-1]+t[i]<g for i in range(5)): stars[sum(t)].append(t)
    blocks=[]
    labeled=0
    for ts in stars.values():
        bot=np.array(ts,dtype=np.int16)
        bp=bot+np.roll(bot,-1,axis=1)
        for t in ts:
            orb={z[i:]+z[:i] for z in (t,t[::-1]) for i in range(5)}
            if t!=min(orb): continue
            top=np.array(t,dtype=np.int16)
            tp=top+np.roll(top,-1)
            pref=np.column_stack((np.zeros(len(bot),np.int16),np.cumsum((bp-tp)[:,:4],axis=1,dtype=np.int16)))
            lo=1-pref.min(axis=1)
            hi=(tp-1-pref).min(axis=1)
            off=np.arange(1,g-1)
            rr,jj=np.where((lo[:,None]<=off)&(off<=hi[:,None]))
            if not len(rr): continue
            x=pref[rr]+off[jj,None]
            tile=lambda z:np.broadcast_to(z,(len(rr),5))
            A=np.hstack((tile(top),tile(g-tp),bot[rr],g-bp[rr],x,tp-x)).astype(np.uint8)
            blocks.append(A)
            labeled+=len(A)*len(orb)
    raw=np.vstack(blocks)
    # Base-8 keys encode ten lengths without collisions since 1 <= L <= 7.
    w=8**np.arange(9,-1,-1,dtype=np.int64)
    reps=[]
    for off in range(0,len(raw),2048):
        A=raw[off:off+2048]
        key=[A[:,j:j+10]@w for j in (0,10,20)]
        ok=np.ones(len(A),bool)
        for p in P:
            ids=np.flatnonzero(ok)
            for i,j in enumerate((0,10,20)):
                if not len(ids): break
                x=A[ids[:,None],p[j:j+10]]@w
                y=key[i][ids]
                ok[ids[x<y]]=False
                ids=ids[x==y]
        if ok.any(): reps.append(A[ok])
    R=np.vstack(reps)
    assert np.all(R[:,F].sum(axis=2)==g)
    stab=sum(np.all(R==R[:,p],axis=1).astype(int) for p in P)
    assert np.all(120%stab==0)
    M=120//stab
    assert int(M.sum())==labeled
    print("k=3 all assignments:",labeled,"orbits:",len(R),flush=True)
    ok=np.ones(len(R),bool)
    # The unit-length and assigned-length parities agree on every facial
    # cycle, hence on the cycle space. Only primal 3-, 5-, 7-cycles matter.
    for r in (3,5,7):
        C=[]
        def visit(s,path):
            u=path[-1]
            if len(path)==r:
                if path[1]<u and G.has_edge(s,u):
                    C.append([eid(path[i-1],v) for i,v in enumerate(path)])
                return
            for v in G[u]:
                if v>s and v not in path: visit(s,path+[v])
        for s in G: visit(s,[s])
        for c in C: ok &= R[:,c].sum(axis=1,dtype=np.uint8)>=g
        print("cycle length, count, surviving orbits, surviving labeled:",r,len(C),int(ok.sum()),int(M[ok].sum()),flush=True)
    R,M=R[ok],M[ok]
    order=sorted(range(len(R)),key=lambda i:R[i].tobytes())
    return R[order],M[order]

R,M=enumerate_rows()
print("enumeration seconds:",round(time.monotonic()-start,2),flush=True)
V=((np.arange(4096)[None,:]>>np.arange(12)[:,None])&1).astype(np.int8)
T=np.stack([V[u]*V[v] for u,v in E])
EQ=np.vstack((np.ones(4096,dtype=np.int8),V))

@lru_cache(maxsize=16384)
def rat(z): return Q(z).limit_denominator(10**6)

def integers(vals):
    fs=[rat(float(z)) for z in vals]
    den=lcm(*(x.denominator for x in fs))
    ns=[int(x*den) for x in fs]
    dt=object if max([den]+list(map(abs,ns)))*10000>=2**62 else np.int64
    return np.array(ns,dtype=dt),den

def optimum(L):
    L=L.astype(int)
    cols=np.flatnonzero(~T[L==1].any(axis=0))
    keep=L!=1
    r=L[keep]//2
    even=L[keep]%2==0
    # Unit demand and palette 2+h. For terminal overlap t, an even
    # length 2r needs 1-t <= r*h; an odd length 2r+1 needs t <= r*h.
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
    h=Q(int(xn[-1]),xd)
    yz,dd=integers(np.r_[sol.eqlin.marginals,sol.ineqlin.marginals])
    y,z=yz[:13],yz[13:]
    assert (z<=0).all() and (y@A+z@B<=c*dd).all() and Q(int(y@rhs+z@ub),dd)==h
    if k*h<=1:
        j=cols[nz[:-1]]
        mass=k*xn[:-1]
        empty=q*xd-int(mass.sum())
        assert empty>=0 and int(mass.sum())+empty==q*xd
        assert (V[:,j]@mass==k*xd).all()
        d=2*(k*xd-T[:,j]@mass)
        assert np.where(L%2==0,d<=L*xd,d>=(q-L)*xd).all()
    return 2+h

hist=Counter()
labeled=Counter()
best=Q(0)
stop=0
for i,row in enumerate(R):
    if i and time.monotonic()-start>267: break
    v=optimum(row)
    hist[v]+=1
    labeled[v]+=int(M[i])
    stop=i+1
    if v>best: best,example,example_i=v,row.tolist(),i
    if v>Q(q,k):
        print("potential violation:",i,str(v),row.tolist(),flush=True)
        break
    if stop%500==0: print("exact optima checked:",stop,"seconds:",round(time.monotonic()-start,1),flush=True)
print("lexicographic interval [0,stop), total eligible orbits:",stop,len(R))
print("chi_f: (orbits, labeled)",[(str(x),hist[x],labeled[x]) for x in sorted(hist)])
print("maximum, index, example:",str(best),example_i,example)
```
