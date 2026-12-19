```python
import itertools as it, math, time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B
def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b:
            yield tuple(sorted(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])))
        return
    for j in G[b]:
        if j>a and j not in path and all(j not in G[h] for h in path[1:-1]):
            yield from holes(path+[j])
C=[c for a in range(12) for c in holes([a])]
rows=[]
for c in C:
    for k in range(1,len(c)+1,2):
        for f0 in it.combinations(c,k):
            f=set(f0)
            rows.append(tuple(-(i+1) if i in f else i+1 for i in c))
R=np.array([[int(i+1 in ts)-int(-i-1 in ts) for i in range(30)] for ts in rows])
neg=(R<0).sum(axis=1)
words=[x for x in range(128) if x.bit_count()==3]
ALL=(1<<35)-1
dist=np.array([[3-(a&b).bit_count() for b in words] for a in words])
adj=[[sum(1<<j for j in range(35) if p-1<=dist[k,j]<=p) for k in range(35)] for p in range(5)]
def coloring(p,anchor):
    a,b=E[anchor]
    dom=[ALL]*12
    dom[a]=1<<words.index(7); dom[b]=1<<words.index(56)
    arcs=[[(j,adj[p[ix[tuple(sorted((i,j)))]]]) for j in G[i]] for i in range(12)]
    def dfs(d):
        sz,i=min((z.bit_count(),i) for i,z in enumerate(d) if z>=0)
        opt=d[i]
        while opt:
            bit=opt&-opt; opt-=bit; c=bit.bit_length()-1
            q=d.copy(); q[i]=-1
            for j,tab in arcs[i]:
                if q[j]>=0:
                    q[j]&=tab[c]
                    if not q[j]: break
            else:
                if all(z<0 for z in q): return {i:c}
                r=dfs(q)
                if r is not None:
                    r[i]=c; return r
        return None
    h=dfs(dom)
    if h is None: return None
    ds=np.array([dist[h[a],h[b]] for a,b in E])
    assert np.all((ds<=p)&(p<=ds+1))
    return ds
def integerize(values):
    z=[F(float(x)).limit_denominator(10**6) for x in values]
    den=math.lcm(*(x.denominator for x in z))
    return den,np.array([int(x*den) for x in z],dtype=object)
def run(U,limit):
    start=time.monotonic()
    I=set(U); N=[i for i in range(30) if i not in I]
    H=nx.Graph(); H.add_nodes_from(G); H.add_edges_from(E[i] for i in U)
    col=nx.bipartite.color(H)
    comp={x:min(cc) for cc in nx.connected_components(H) for x in cc}
    h=Solver(name="cadical195"); h.add_clause([1]); top=1
    def new():
        nonlocal top
        top+=1; return top
    def add(*ls):
        if 1 not in ls: h.add_clause([int(z) for z in ls if z!=-1])
    q={i:[new(),new()] for i in N}
    for a,b in q.values(): add(a,-b)
    def ge(i,k):
        if i in I: return 1 if k<=4 else -1
        return 1 if k<=1 else -1 if k>3 else q[i][k-2]
    def fix(i,p):
        return [ge(i,p),-ge(i,p+1)]
    @lru_cache(None)
    def le(ts,r):
        if r<0: return -1
        if r>=2*len(ts): return 1
        if len(ts)==1:
            t=ts[0]
            return -ge(t-1,r+2) if t>0 else ge(-t-1,3-r)
        n=len(ts)//2; a,b=ts[:n],ts[n:]; z=new()
        for k in range(max(0,r+1-2*len(b)),min(2*len(a),r+1)+1):
            add(-z,le(a,k-1),le(b,r-k))
        for k in range(max(0,r-2*len(b)),min(2*len(a),r)+1):
            add(z,-le(a,k),-le(b,r-k))
        return z
    ls=[]
    for ts in rows:
        rem=tuple(t for t in ts if abs(t)-1 not in I)
        base=sum((8 if t>0 else 1) if abs(t)-1 in I else (2 if t>0 else 3) for t in ts)
        ls.append([le(rem,(z-base)//2) for z in (7,9,11,13,15)])
        add(-ls[-1][0])
    l7,l9,l11,l13,l15=np.array(ls).T
    def wide(head,*arrs):
        add(*(set(head).union(*(t.tolist() for t in arrs))))
    # Midpoints stay strictly within this fixed skeleton: only 2 -> 1,3.
    for i in N:
        wide([-ge(i,2),ge(i,3)],l9[R[:,i]!=0])
    for i,j in it.combinations(N,2):
        for sg in (-1,1):
            a=abs(R[:,i]+sg*R[:,j])
            wide([-ge(i,2),ge(i,3),-ge(j,2),ge(j,3)],l9[a==1],l11[a==2])
    cuts=D[:2048][np.all(D[:2048,U],axis=1)]
    for d in cuts:
        k=neg+R@d
        assert np.all(k%2==1) and max(k)<=5
        wide([],l11[k==3],l15[k==5])
    # Require failure of every four-class palette, by the contracted-component criterion.
    bad=[]; groups={}
    @lru_cache(None)
    def conj(t):
        z=new()
        for a in t: add(-z,a)
        add(z,*[-a for a in t])
        return z
    for i in N:
        a,b=E[i]; sig=col[a]^col[b]; c,d=sorted((comp[a],comp[b]))
        if c==d:
            bad.append(-ge(i,3) if sig else ge(i,2))
        else:
            group=groups.setdefault((c,d),[])
            for j,s in group:
                for x,y in it.product((1,3),repeat=2):
                    if (x!=y)!=(sig!=s):
                        bad.append(conj(tuple(fix(i,x)+fix(j,y))))
            group.append((i,sig))
    add(*bad)
    ids=np.flatnonzero(~np.any(B[:,u[list(U)]]*B[:,v[list(U)]],axis=1))
    V=np.r_[D[ids].T,(1-D[ids]).T]
    def price(p):
        rhs=np.r_[2*p,9-2*p]
        r=linprog(-np.ones(len(ids)),A_ub=V,b_ub=rhs,A_eq=S[ids].T,b_eq=np.ones(12),method="highs")
        assert r.success
        pos=np.flatnonzero(r.x>1e-9); den,x=integerize(r.x[pos])
        lhs=V[:,pos]@x
        assert min(x)>=0 and all(S[ids[pos]].T@x==den) and all(lhs<=den*rhs)
        g,y=integerize(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
        assert min(y[12:])>=0 and min(S[ids]@y[:12]+V.T@y[12:])>=g
        T=F(int(sum(x)),den)
        assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
        if T<7:
            w=y[12:]; a=2*y[:12].copy()
            for i,(b,c) in enumerate(E):
                a[b]+=w[i]+w[30+i]; a[c]+=w[i]+w[30+i]
            a=np.maximum(a,0); weights=2*w
            ends=B[ids][:,u]+B[ids][:,v]
            W=sum(a)+sum((rhs-1)*weights)
            alpha=max(B[ids]@a+((rhs-np.c_[ends,ends])//2)@weights)
            assert 3*W>7*alpha
            print("WIN",p.tolist(),a.tolist(),weights.tolist(),W,alpha,flush=True)
        return 2*T/(T-1),lhs,den
    stats=Counter(); opt=Counter(); best=F(0); record=None
    while time.monotonic()-start<limit:
        if not h.solve():
            stats["exhausted"]=1
            break
        m=set(h.get_model())
        p=np.array([4 if i in I else 1+sum(a in m for a in q[i]) for i in range(30)])
        L=2*R@p+9*neg
        assert min(L)>=9 and all(min(2*R@(p-d)+7*neg)<7 for d in cuts)
        chi,lhs,den=price(p)
        opt[str(chi)]+=1
        if chi>best: best=chi; record="".join(map(str,p))
        if chi>F(7,3): break
        # The LP certificate also covers each profile in its extension intervals.
        lo=[(int(z)+2*den-1)//(2*den) for z in lhs[:30]]
        hi=[(9*den-int(z))//(2*den) for z in lhs[30:]]
        def block(lo,hi):
            assert all(lo[i]<=p[i]<=hi[i] for i in range(30))
            add(*[-ge(i,lo[i]) for i in N],*[ge(i,hi[i]+1) for i in N])
        block(lo,hi)
        ds=coloring(p,U[0])
        if ds is not None: block(ds,ds+1); stats["unscaled boxes"]+=1
        else: stats["fractional only"]+=1
    h.delete()
    print("unit edges",U,"stats",dict(stats),"exact optima at priced profiles",dict(opt),
          "highest",str(best),record,"seconds",round(time.monotonic()-start,2),flush=True)

for U,seconds in [
    ((3,4,7,9,11,16,18,20),65),
    ((1,2,9,11,13,17,24),55),
    ((1,3,5,9,13,17),55),
    ((1,3,6,10,11),55)]:
    run(U,seconds)
```
