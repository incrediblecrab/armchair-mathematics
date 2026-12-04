```python
import itertools as it
import math, time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(a,b): return ix[tuple(sorted((a,b)))]
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B

# Verify the strongest new restricted-palette failure on the actual graph,
# not just the terminal LP. Each mask below is the support of one color.
p=np.array(list(map(int,"432434111134112233132212414344")))
masks=[408,605,605,1037,1153,1153,1181,1181,1410,1490,1506,1506,1506,
       2418,2418,2564,2572,2594,2597,2597,2685,2858,2906]
colors={i:{j for j,m in enumerate(masks) if (m>>i)&1} for i in G}
palette=set(range(23))
def extend(A,B,L):
    Z=B
    if L%2:
        keep=A-B
        Z=keep|set(sorted(palette-A-B)[:10-len(keep)])
        assert len(Z)==10 and not Z&B
    path=[A]
    for j in range(L//2):
        X=path[-1]
        Y=(X-set(sorted(X-Z)[:3]))|set(sorted(Z-X)[:3])
        M=set(sorted(palette-X-Y)[:10])
        assert len(M)==10
        path.extend([M,Y])
    assert path[-1]==Z
    if L%2: path.append(B)
    return path

H=nx.Graph()
positive={0,1,2,7,8,9,10,11}
paths=[]
for j in range(60):
    i=j%30; a,b=E[i]; L=int(2*p[i] if j<30 else 9-2*p[i])
    interior=[(j,k) for k in range(1,L)]
    vs=[a,*interior,b]
    paths.append(vs)
    cs=extend(colors[a],colors[b],L)
    colors.update(zip(interior,cs[1:-1]))
    H.add_edges_from(zip(vs,vs[1:]))
    if j in (12,34,38,55): positive.update(interior)
assert all(len(colors[a])==10 for a in H) and all(not colors[a]&colors[b] for a,b in H.edges())
cover=nx.Graph()
for a,b in H.edges():
    for j in (0,1): cover.add_edge((a,j),(b,1-j))
g=min(nx.shortest_path_length(cover,(a,0),(a,1)) for a in H)
assert nx.check_planarity(H)[0] and g==9
vs=sorted(positive,key=repr)
neighbors=[sum(1<<j for j,b in enumerate(vs) if H.has_edge(a,b)) for a in vs]
@lru_cache(None)
def alpha(mask):
    if not mask: return 0
    bit=mask&-mask; j=bit.bit_length()-1
    return max(alpha(mask-bit),1+alpha((mask-bit)&~neighbors[j]))
A=alpha((1<<len(vs))-1)
assert (len(vs),A)==(23,10)
pent=(3,27,24,26,4)
assert nx.is_connected(nx.Graph([E[i] for i in pent]))
assert all(d==2 for a,d in nx.Graph([E[i] for i in pent]).degree())
print("expanded record: vertices, edges, odd girth, W, A, colors, multiplicity",
      len(H),H.number_of_edges(),g,len(vs),A,len(masks),10,
      "positive interior paths",[(E[j%30],len(paths[j])-1) for j in (12,34,38,55)],
      "fatal pentagon odd lengths",[len(paths[30+i])-1 for i in pent],flush=True)

# Exhaust path-shaped unit skeletons, beginning with five units. Only
# symmetric midpoint moves of label 2 are used, so endpoints never leave
# the fixed skeleton. An extreme profile not lifted from k=2 and not
# certified by the six-cut theorem is tested with unrestricted colors.
autos=[[edge(f[a],f[b]) for a,b in E] for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def path_reps(k):
    seen=set(); out=[]
    def visit(path,es):
        if len(es)==k:
            if path[0]>path[-1]: return
            z=tuple(sorted(es))
            if z not in seen:
                orb={tuple(sorted(f[i] for i in z)) for f in autos}
                seen.update(orb); out.append((z,len(orb)))
            return
        for b in sorted(G[path[-1]]):
            if b not in path: visit(path+(b,),es+(edge(path[-1],b),))
    for a in range(12): visit((a,),())
    return out

def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b: yield tuple(sorted(edge(i,j) for i,j in zip(path,path[1:]+path[:1])))
        return
    for z in G[b]:
        if z>a and z not in path and all(z not in G[j] for j in path[1:-1]):
            yield from holes(path+[z])
rows=[tuple(-i-1 if i in f else i+1 for i in c)
      for a in G for c in holes([a]) for k in range(1,len(c)+1,2) for f in it.combinations(c,k)]
R=np.array([[int(i+1 in t)-int(-i-1 in t) for i in range(30)] for t in rows],dtype=np.int16)
neg=(R<0).sum(axis=1)
ds=D[:2048].astype(np.int16)
touch=[np.flatnonzero(R[:,i]!=0) for i in range(30)]
pairs={}
for i,j in it.combinations(range(30),2):
    pairs[i,j]=[(np.flatnonzero(a==1),np.flatnonzero(a==2)) for sg in (-1,1)
                for a in [abs(R[:,i]+sg*R[:,j])]]
words=[x for x in range(128) if x.bit_count()==3]
dist=[[3-(x&y).bit_count() for y in words] for x in words]
adj=[[sum(1<<j for j,z in enumerate(ds0) if p-1<=z<=p) for ds0 in dist] for p in range(5)]
inc=[[(b,edge(a,b)) for b in sorted(G[a])] for a in range(12)]
scopes=[(J,[i for i,(a,b) in enumerate(E) if a not in J and b not in J])
        for J in nx.find_cliques(nx.complement(G))]
def coloring(p,anchor):
    dom=[(1<<35)-1]*12; a,b=E[anchor]
    dom[a]=1<<words.index(7); dom[b]=1<<words.index(56)
    c=[-1]*12
    def dfs(d):
        sz,i=min((z.bit_count(),i) for i,z in enumerate(d) if z>=0)
        opt=d[i]
        while opt:
            bit=opt&-opt; opt-=bit; w=bit.bit_length()-1
            q=d.copy(); q[i]=-1; c[i]=w
            for j,e in inc[i]:
                if q[j]>=0:
                    q[j]&=adj[p[e]][w]
                    if not q[j]: break
            else:
                if max(q)<0 or dfs(q): return True
        return False
    return c if dfs(dom) else None

def exactlp(p):
    rhs=np.r_[2*p,9-2*p]
    V=np.r_[D.T,(1-D).T]
    r=linprog(-np.ones(4096),A_ub=V,b_ub=rhs,A_eq=S.T,b_eq=np.ones(12),method="highs")
    assert r.success
    def ints(xx):
        f=[F(float(z)).limit_denominator(10**6) for z in xx]
        h=math.lcm(*(z.denominator for z in f))
        return h,np.array([int(h*z) for z in f],dtype=object)
    j=np.flatnonzero(r.x>1e-9); den,x=ints(r.x[j])
    assert min(x)>=0 and all(S[j].T@x==den) and all(V[:,j]@x<=rhs*den)
    g,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S@y[:12]+V.T@y[12:])>=g
    T=F(int(sum(x)),den)
    assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
    if T<7:
        a=2*y[:12].copy(); w=y[12:]
        for i,(b,c) in enumerate(E):
            for z in (b,c): a[z]+=w[i]+w[30+i]
        a=np.maximum(a,0); w=2*w
        ends=B[:,u]+B[:,v]; valid=np.all(ends[:,p==4]<2,axis=1)
        W=sum(a)+(rhs-1)@w
        A=max((B@a+((rhs-np.c_[ends,ends])//2)@w)[valid])
        assert 3*W>7*A
        print("WIN",p.tolist(),a.tolist(),w.tolist(),W,A,flush=True)
    return 2*T/(T-1)

def screen(U):
    N=[i for i in range(30) if i not in U]
    h=nx.Graph(); h.add_nodes_from(G); h.add_edges_from(E[i] for i in U)
    col=nx.bipartite.color(h)
    cc={v:min(g) for g in nx.connected_components(h) for v in g}
    with Solver(name="cadical195") as s:
        top=1; s.add_clause([1])
        def new():
            nonlocal top
            top+=1; return top
        def add(*a):
            if 1 not in a: s.add_clause([int(x) for x in a if x!=-1])
        q={i:(new(),new()) for i in N}
        for a,b in q.values(): add(a,-b)
        def ge(i,z):
            if i in U: return 1 if z<=4 else -1
            return 1 if z<=1 else -1 if z>3 else q[i][z-2]
        @lru_cache(None)
        def normalized(t):
            if not t: return 1
            if len(t)==1: return t[0]
            z=new()
            for l in t: add(-z,l)
            add(z,*[-l for l in t])
            return z
        def AND(ls):
            ls=set(ls)
            if -1 in ls or any(-l in ls for l in ls): return -1
            return normalized(tuple(sorted(ls-{1})))
        def OR(ls): return -AND(-l for l in ls)
        @lru_cache(None)
        def le(ts,r):
            if r<0: return -1
            if r>=2*len(ts): return 1
            if len(ts)==1:
                t=ts[0]
                return -ge(t-1,r+2) if t>0 else ge(-t-1,3-r)
            m=len(ts)//2; a,b=ts[:m],ts[m:]; z=new()
            for k in range(max(0,r+1-2*len(b)),min(2*len(a),r+1)+1):
                add(-z,le(a,k-1),le(b,r-k))
            for k in range(max(0,r-2*len(b)),min(2*len(a),r)+1):
                add(z,-le(a,k),-le(b,r-k))
            return z
        ls=[]
        for ts in rows:
            rem=tuple(t for t in ts if abs(t)-1 not in U)
            base=sum((8 if t>0 else 1) if abs(t)-1 in U else (2 if t>0 else 3) for t in ts)
            add(-le(rem,(7-base)//2))
            ls.append([le(rem,(z-base)//2) for z in (9,11,15)])
        l9,l11,l15=np.array(ls).T
        def wide(head,*arrs):
            ls=set(head)
            for arr in arrs: ls.update(arr.tolist())
            add(*ls)
        for i in N: wide([-ge(i,2),ge(i,3)],l9[touch[i]])
        for i,j in it.combinations(N,2):
            for a,b in pairs[i,j]:
                wide([-ge(i,2),ge(i,3),-ge(j,2),ge(j,3)],l9[a],l11[b])
        for d in ds[np.all(ds[:,U],axis=1)]:
            k=neg+R@d
            wide([],l11[k==3],l15[k==5])
        bad=[]; groups={}
        for i in N:
            a,b=E[i]; sig=col[a]^col[b]; c,d=sorted((cc[a],cc[b]))
            if c==d: bad.append(-ge(i,3) if sig else ge(i,2))
            else:
                for j,t in groups.setdefault((c,d),[]):
                    for x,y in it.product((1,3),repeat=2):
                        if (x!=y)!=(sig!=t):
                            bad.append(AND((ge(i,x),-ge(i,x+1),ge(j,y),-ge(j,y+1))))
                groups[c,d].append((i,sig))
        add(*bad)
        allowed=[[AND((ge(i,d),-ge(i,d+2))) for d in range(4)] for i in range(30)]
        n=0; opt=Counter()
        while time.monotonic()-start<246:
            if not s.solve(): return True,n,opt
            m=set(s.get_model())
            p=np.array([4 if i in U else 1+sum(l in m for l in q[i]) for i in range(30)])
            assert min(2*(R@p)+9*neg)>=9
            C=coloring(p,U[0])
            if C is None:
                chi=exactlp(p); opt[str(chi)]+=1
                add(*[-ge(i,p[i]) for i in N],*[ge(i,p[i]+1) for i in N])
                if chi>F(7,3): return False,n,opt
                continue
            assert all(p[i]-1<=dist[C[a]][C[b]]<=p[i] for i,(a,b) in enumerate(E))
            fixed=[allowed[i][dist[C[a]][C[b]]] for i,(a,b) in enumerate(E)]
            star=[OR(AND(allowed[i][dist[w][C[b]]] for b,i in inc[a]) for w in range(35))
                  for a in range(12)]
            for J,edges in scopes:
                add(*[-fixed[i] for i in edges],*[-star[a] for a in J])
            n+=1
        return False,n,opt

for k in (5,6,7,8):
    rs=path_reps(k); done=labeled=covers=nonempty=0; exact=Counter()
    for U,m in rs:
        ok,n,o=screen(U); covers+=n; exact.update(o)
        if not ok: break
        done+=1; labeled+=m; nonempty+=bool(n or o)
    print("path unit count",k,"exhausted orbits",done,"of",len(rs),
          "exhausted labeled skeletons",labeled,"of",sum(m for U,m in rs),
          "completed orbits with survivors",nonempty,"unrestricted coloring covers",covers,
          "unscaled failures priced",dict(exact),"seconds",round(time.monotonic()-start,1),flush=True)
    if done<len(rs): break
```
