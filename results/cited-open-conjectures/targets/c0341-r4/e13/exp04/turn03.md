```python
import time, math, json, zlib, base64
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix,bmat
from scipy.sparse.csgraph import shortest_path
from pysat.solvers import Solver

H=nx.Graph()
H.add_nodes_from(range(16))
P={}
def chain(u,v,l):
    p=[u]+list(range(len(H),len(H)+l-1))+[v]
    nx.add_path(H,p)
    P[u,v]=p
    P[v,u]=p[::-1]
def edge(u,v): return (min(u,v),max(u,v))
F=[]
def face(*vs):
    f=sum((P[u,v][:-1] for u,v in zip(vs,vs[1:]+vs[:1])),[])
    assert len(set(f))==len(f)==13
    F.append(f)
for i in range(4): chain(i,(i+1)%4,1)
for w in range(2):
    x=w+2
    a,b,y,c,d,z=range(4+6*w,10+6*w)
    for u,v,l in [(x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),(y,c,1),
                  (y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)]: chain(u,v,l)
    face(x,a,b);face(y,a,b);face(y,c,d);face(z,c,d)
    face(w,(w+1)%4,x,a,y,c,z); face(w,(w-1)%4,x,b,y,d,z)
inc=defaultdict(list)
for i,f in enumerate(F):
    for u,v in zip(f,f[1:]+f[:1]): inc[edge(u,v)].append(i)
assert len(H)==68 and len(inc)==78 and all(len(ij)==2 for ij in inc.values())
E=sorted(e for e,(i,j) in inc.items() if set(F[i])&set(F[j])==set(e))
def around(f,u,v):
    a=f.index(u)
    d=-1 if f[(a+1)%13]==v else 1
    return [f[(a+d*k)%13] for k in range(12)]
@lru_cache(None)
def disk(e):
    i,j=inc[e];u,v=e
    rim=around(F[i],u,v)+around(F[j],v,u)
    order=rim+sorted(set(H)-set(rim)); ix={v:i for i,v in enumerate(order)}
    g=nx.Graph()
    g.add_nodes_from(range(68))
    g.add_edges_from((ix[u],ix[v]) for u,v in H.edges if edge(u,v)!=e)
    assert len(set(rim))==24 and all(g.has_edge(j,(j+1)%24) for j in range(24))
    return rim,g
def autom(t,start,sign):
    m={}; mf={}; stack=[(0,t,start,sign)]
    while stack:
        i,j,a,d=stack.pop()
        if i in mf:
            if mf[i]!=(j,a,d): return
            continue
        mf[i]=(j,a,d)
        for k,u in enumerate(F[i]):
            v=F[j][(a+d*k)%13]
            if u in m and m[u]!=v: return
            m[u]=v
        for k,u in enumerate(F[i]):
            v=F[i][(k+1)%13];p,q=m[u],m[v]
            ii=sum(inc[edge(u,v)])-i; jj=sum(inc[edge(p,q)])-j
            h=F[ii].index(u); b=F[jj].index(p)
            di=1 if F[ii][(h+1)%13]==v else -1
            dj=1 if F[jj][(b+1)%13]==q else -1
            dd=di*dj
            stack.append((ii,jj,(b-dd*h)%13,dd))
    if len(set(m.values()))==len(m)==68: return m
autos=[m for t in range(12) for a in range(13) for d in (1,-1) if (m:=autom(t,a,d))]
def image(m,e): return edge(m[e[0]],m[e[1]])
groups={}
for e in E:
    orb=sorted({image(m,e) for m in autos})
    groups[orb[0]]=orb
reps=sorted(groups)
def motion(m,e):
    r=disk(e)[0]
    s=r.index(m[r[0]]); d=1 if r[(s+1)%24]==m[r[1]] else -1
    assert all(r[(s+d*j)%24]==m[r[j]] for j in range(24))
    return s,d
stab={e:{motion(m,e) for m in autos if image(m,e)==e} for e in reps}
def comp(a,b): return ((a[0]+a[1]*b[0])%24,a[1]*b[1])
def inv(a): return (-a[0]*a[1]%24,a[1])
jobs=[]
for i,e in enumerate(reps):
    for h in reps[i:]:
        seen=set()
        for s in list(range(1,24,2))+list(range(0,24,2)):
            for d in (1,-1):
                if (s,d) in seen: continue
                orb={comp(a,comp((s,d),b)) for a in stab[h] for b in stab[e]}
                if e==h: orb|={inv(a) for a in orb}
                assert not(seen&orb)
                seen|=orb
                jobs.append((e,h,s,d,len(orb)*len(groups[e])*len(groups[h])*(1 if e==h else 2)))
        assert len(seen)==48
assert sum(j[-1] for j in jobs)==19200
print("embedding automorphisms",len(autos),"groups",groups,"representatives",len(jobs),flush=True)

def glue(e,h,s,d):
    G=disk(e)[1].copy()
    def back(v): return d*(v-s)%24 if v<24 else v+44
    G.add_edges_from((back(u),back(v)) for u,v in disk(h)[1].edges)
    assert len(G)==112 and nx.number_of_selfloops(G)==0
    return G
def oddg(G):
    n=len(G)
    a=csr_matrix(nx.to_scipy_sparse_array(G,nodelist=list(range(n)),dtype=np.int32,format="csr"))
    b=bmat([[None,a],[a,None]],format="csr")
    ds=shortest_path(b,directed=False,unweighted=True,indices=np.arange(n,dtype=np.int32))
    return int(np.diag(ds[:,n:]).min())
def cyclemap(G):
    core={v for v in G if G.degree(v)!=2}|{0,1}
    ix={v:i for i,v in enumerate(sorted(core))}
    def lit(v,c): return 1+11*ix[v]+c%11
    cnf=[[lit(0,0)],[lit(1,1)]]
    for v in core:
        cnf.append([lit(v,c) for c in range(11)])
        cnf.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(11),2))
    chains=[];done=set()
    for u in sorted(core):
        for v in G[u]:
            if edge(u,v) in done: continue
            p=[u,v]
            while p[-1] not in core:
                x,y=p[-2:];p.append(next(z for z in G[y] if z!=x))
            done.update(edge(a,b) for a,b in zip(p,p[1:]))
            chains.append(p)
            l=len(p)-1; ds=sorted({(2*j-l)%11 for j in range(l+1)})
            if len(ds)==11: continue
            for a,b in [(u,p[-1]),(p[-1],u)]:
                for c in range(11): cnf.append([-lit(a,c)]+[lit(b,c+t) for t in ds])
    assert len(done)==G.number_of_edges()
    with Solver(name="g4",bootstrap_with=cnf) as solver:
        if not solver.solve(): return False
        mod=set(solver.get_model())
    col={v:next(c for c in range(11) if lit(v,c) in mod) for v in core}
    for p in chains:
        l=len(p)-1
        j=next(j for j in range(l+1) if (col[p[0]]+2*j-l-col[p[-1]])%11==0)
        for k,v in enumerate(p[1:-1],1): col[v]=(col[p[0]]+2*min(j,k)-k)%11
    assert len(col)==len(G) and all((col[v]-col[u])%11 in (1,10) for u,v in G.edges)
    return True

def masks():
    p,q=[0],[0,1]
    for j in range(1,24): p,q=q,q+[m|(1<<j) for m in p]
    return np.array([m for m in q if not(m&1 and m&(1<<23))],np.uint32)
M=masks()
B=((M[:,None]>>np.arange(24,dtype=np.uint32))&1).astype(np.int8)
pop=B.sum(axis=1,dtype=np.int16)
@lru_cache(None)
def twist(s,d):
    a=np.zeros_like(M)
    for j in range(24): a|=((M>>j)&1)<<((s+d*j)%24)
    ix=np.searchsorted(M,a).astype(np.int32)
    assert np.array_equal(M[ix],a)
    return ix
@lru_cache(None)
def table(e):
    g=disk(e)[1]
    adj=[sum(1<<(u-24) for u in g[v] if u>=24) for v in range(24,68)]
    @lru_cache(None)
    def alpha(T):
        if not T: return 0
        C=todo=T&-T
        while todo:
            b=todo&-todo;todo^=b
            a=adj[b.bit_length()-1]&T&~C;C|=a;todo|=a
        if C!=T: return alpha(C)+alpha(T^C)
        v=max((i for i in range(44) if T>>i&1),key=lambda i:(adj[i]&T).bit_count())
        R=T^(1<<v)
        return max(alpha(R),1+alpha(R&~adj[v]))
    ok=np.ones(len(M),bool)
    avail=np.full(len(M),(1<<44)-1,np.uint64)
    for j in range(24):
        a=sum(1<<(v-24) for v in g[j] if v>=24)
        if a: avail[B[:,j]!=0]&=np.uint64(((1<<44)-1)^a)
        for v in g[j]:
            if j<v<24 and v-j not in (1,23): ok&=(B[:,j]&B[:,v])==0
    ts,ix=np.unique(avail[ok],return_inverse=True)
    ans=np.full(len(M),-1000,np.int16)
    ans[ok]=np.array([alpha(int(t)) for t in ts],np.int16)[ix]
    return ans
start=time.monotonic()
stats=Counter(); alphas=Counter(); bypair=defaultdict(Counter); misses=[]
for i,(e,h,s,d,mult) in enumerate(jobs):
    G=glue(e,h,s,d)
    og=oddg(G)
    # Plane disks embed on opposite hemispheres under either orientation.
    if e==h==(0,1): assert nx.check_planarity(G)[0]
    if og>=13:
        unit=int((pop+table(e)+table(h)[twist(s,d)]).max())
        ok=cyclemap(G)
        alphas[unit]+=mult
        if not ok: misses.append(i)
    else: ok=None
    stats[og,ok]+=mult
    bypair[e,h][og,ok]+=1
    if i%150==0: print("index",i,"seconds",round(time.monotonic()-start,1),"stats",stats,flush=True)
    if time.monotonic()-start>252: break
print("last",i,"weighted stats",stats,"unit alpha",alphas,"no C11 map count",len(misses),
      "indices",misses if len(misses)<100 else base64.b64encode(zlib.compress(json.dumps(misses).encode())).decode(),flush=True)
for p,row in bypair.items(): print("edge pair",p,"representative counts",dict(row))
```
