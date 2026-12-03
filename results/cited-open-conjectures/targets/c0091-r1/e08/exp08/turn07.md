```python
import itertools as I, time
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
def elapsed(): return round(time.monotonic()-start, 1)
P = list(I.permutations(range(3)))
Q = list(I.permutations(range(4)))

def raw():
    H=nx.Graph([(0,1)])
    for k,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        H.add_edges_from([(a,k),(k,b),(k,k+5)])
    nx.add_cycle(H,range(9,14))
    M=nx.Graph()
    def site(o,cs,ps):
        for c in cs: nx.add_cycle(M,[o+x for x in c])
        for p in ps: nx.add_path(M,[o+x for x in p])
    site(0,[(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
    site(12,[(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)])
    for o in (24,34,44): site(o,[(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)])
    ps=[(11,8,10,9),(22,20,21,23)]+[tuple(o+x for x in (9,8,7,6)) for o in (24,34,44)]
    for i,j in I.combinations(range(5),2): M.add_edge(ps[i][j-1],ps[j][i])
    for keep in I.combinations(range(5),2):
        cut=[i for i in range(5) if i not in keep]
        L=[4+i for i in cut]; R=[9+i for i in cut]
        g=H.copy(); g.remove_edges_from(zip(L,R))
        for d in range(3):
            for seq in I.product(tuple(I.product(range(3),repeat=2)),repeat=d):
                h=g.copy(); l=L.copy(); r=R.copy()
                for s,(i,j) in enumerate(seq):
                    a=14+2*s; b=a+1
                    h.add_edges_from([(l[i],a),(a,b),(b,r[j])]); l[i]=a; r[j]=b
                yield ('S'+str(d),keep,seq),h,tuple(l),tuple(r)
    for name,g in [('H',H),('M',M)]:
        for u,v in I.combinations(sorted(g),2):
            if nx.shortest_path_length(g,u,v)<3: continue
            h=g.copy(); h.remove_nodes_from((u,v))
            if nx.is_connected(h): yield (name,u,v),h,tuple(sorted(g[u])),tuple(sorted(g[v]))

def tiles():
    ts=[]; groups=defaultdict(list)
    match=nx.algorithms.isomorphism.categorical_node_match('side',0)
    for t in raw():
        key,g,l,r=t
        for v in g: g.nodes[v]['side']=1 if v in l else 2 if v in r else 0
        sig=(key[0],nx.weisfeiler_lehman_graph_hash(g,node_attr='side',iterations=6))
        if not any(nx.is_isomorphic(ts[i][1],g,node_match=match) for i in groups[sig]):
            groups[sig].append(len(ts)); ts.append(t)
    return ts

def solver(t):
    _,g,l,r=t
    vs=sorted(g); n=len(vs); ix={v:i for i,v in enumerate(vs)}
    nb=[[ix[w] for w in g[v]] for v in vs]+[[] for j in l+r]
    ends=tuple(z for j,v in enumerate(l) for z in (n+j,ix[v]))+tuple(
        z for j,v in enumerate(r) for z in (ix[v],n+len(l)+j))
    for j,v in enumerate(l+r): nb[ix[v]].append(n+j); nb[n+j].append(ix[v])
    x=lambda v,c:4*v+c+1
    cnf=[]
    for v,adj in enumerate(nb):
        row=[x(v,c) for c in range(4)]
        cnf.append(row); cnf.extend([[-a,-b] for a,b in I.combinations(row,2)])
        for w in adj:
            if v<w: cnf.extend([[-x(v,c),-x(w,c)] for c in range(4)])
        if v<n:
            a,b,d=adj
            for c in range(4): cnf.append([-x(a,c),-x(b,c),-x(d,c)])
            for i,j,k in I.permutations(range(4),3): cnf.append([-x(a,i),-x(b,j),-x(d,k)])
    return Solver(name='g4',bootstrap_with=cnf),ends

def canon(a):
    d={}; return tuple(d.setdefault(x,len(d)) for x in a)
def perm(s,p): return tuple(s[2*i+j] for i in p for j in (0,1))
def sw(s): return tuple(s[i^1] for i in range(6))
def bits(a): return int.from_bytes(np.packbits(a.ravel(),bitorder='little').tobytes(),'little')
def unpack(z,n): return np.unpackbits(np.frombuffer(z.to_bytes((n+7)//8,'little'),np.uint8),bitorder='little')[:n]

S=sorted({sum(w,()) for f in [(1,2,3,0),(3,0,1,2),(1,0,3,2)]
          for w in I.product([(i,f[i]) for i in range(4)],repeat=3)})
keys={}
for a,b in I.product(S,repeat=2):
    k=canon(a+b); keys.setdefault(k,len(keys))
K=len(keys)
maps=[]
for rev,p in I.product(range(2),P):
    js=[]
    for k in keys:
        a,b=perm(k[:6],p),k[6:]
        if rev: a,b=sw(b),sw(a)
        js.append(keys[canon(a+b)])
    maps.append(js)
maps=np.array(maps,np.int32)
tr=[keys[canon(k[6:]+k[:6])] for k in keys]
patterns=np.array(list(keys),np.int32)
ts=tiles(); U=Counter(); ex=defaultdict(list)
for ti,t in enumerate(ts):
    sl,e=solver(t)
    ass=(patterns+(np.array(e,dtype=np.int32)*4+1)).tolist()
    z=np.fromiter((sl.solve(assumptions=q) for q in ass),np.uint8,count=K)
    sl.delete()
    for j,row in enumerate(z[maps]):
        a=bits(row); U[a]+=1; ex[a].append((ti,j))
    if (ti+1)%350==0: print('tables',ti+1,elapsed(),flush=True)

# A joint orbit is a certificate for every simultaneous renaming, even
# outside the initial S. Lift to the full palette-invariant state domain.
D=sorted({tuple(g[c] for c in s) for s in S for g in Q})
roots=sorted({canon(s) for s in D})
ix=np.array([[keys.get(canon(a+b),K) for b in D] for a in D],np.int16)
ir=ix[[D.index(a) for a in roots]]
n=len(D); q=(n+7)//8; w=(n+63)//64
ar=np.arange(q)[:,None]
@lru_cache(maxsize=6000)
def vec(a): return np.r_[unpack(a,K),np.uint8(0)]
@lru_cache(maxsize=6000)
def rows(a): return np.packbits(vec(a)[ir],axis=1,bitorder='little').T.copy()
@lru_cache(maxsize=5)
def lut(b):
    h=np.zeros((8*q,8*w),np.uint8)
    h[:n,:q]=np.packbits(vec(b)[ix],axis=1,bitorder='little')
    h=h.view('<u8')
    L=np.empty((q,256,w),np.uint64); L[:,0]=0
    for j in range(8):
        v=1<<j
        L[:,v:2*v]=L[:,:v] | h[j::8,None,:]
    return L
@lru_cache(maxsize=7000)
def prod(a,b):
    v=np.bitwise_or.reduce(lut(b)[ar,rows(a)],axis=0)
    mask=np.unpackbits(v.view(np.uint8),axis=1,bitorder='little')[:,:n].view(bool)
    found=np.zeros(K+1,np.uint8); found[ir[mask]]=1
    return bits(found[:K])
@lru_cache(maxsize=6000)
def transpose(a): return bits(vec(a)[tr])

groups=[]; members=[]; floors=[]
for a in sorted(U,key=lambda x:(x.bit_count(),x)):
    size=a.bit_count(); best=-1; score=-1
    for j,b in enumerate(groups):
        common=(b&a).bit_count()
        if common==b.bit_count():
            best=j; break
        if common>=floors[j] and common>score: best=j; score=common
    if best<0:
        groups.append(a); members.append([a]); floors.append(max(1,(size*35+99)//100))
    else:
        groups[best]&=a; members[best].append(a)
weights=[sum(U[a] for a in c) for c in members]
G=len(groups); W=sum(weights); gt=[transpose(a) for a in groups]
print('lifted states, root rows, orbit bits, groups, labels:',n,len(roots),K,G,W,
      'time',elapsed(),flush=True)
# Independent direct Boolean multiplication controls for the lookup routine.
for i,j in [(0,1),(1,0),(3,G-1),(G-1,G//3)]:
    direct=vec(groups[i])[ir].astype(bool) @ vec(groups[j])[ix].astype(bool)
    found=np.zeros(K+1,np.uint8); found[ir[direct]]=1
    assert prod(groups[i],groups[j])==bits(found[:K])

todo=[]; outstanding=0; covered=0
for j,b in enumerate(groups):
    for i in range(j+1):
        p=prod(groups[i],b)
        for k in range(i+(i!=j),G):
            mult=1 if i==j==k else 3
            wt=mult*weights[i]*weights[j]*weights[k]
            if p&gt[k]: covered+=wt
            else:
                todo.append((i,j,k,mult)); outstanding+=wt
    if (j+1)%75==0:
        print('triple kernel columns',j+1,'proved',covered,'unresolved so far',outstanding,'time',elapsed(),flush=True)
assert covered+outstanding==W**3
print('ALL TRIPLES: proved',covered,'of',W**3,'unresolved canonical group triples',
      len(todo),'represented',outstanding,'time',elapsed(),flush=True)

def splitgroup(i):
    if i in children: return children[i]
    m=members[i]
    # Similar relations together tend to preserve larger intersections.
    seed=m[0]; m=sorted(m,key=lambda a:((a^seed).bit_count(),a))
    ids=[]
    for part in (m[:len(m)//2],m[len(m)//2:]):
        z=part[0]
        for x in part[1:]: z &= x
        ids.append(len(groups)); groups.append(z); gt.append(transpose(z))
        members.append(part); weights.append(sum(U[a] for a in part))
    children[i]=ids
    return ids

def graph(labels):
    g=nx.Graph(); sides=[]
    for h,(ti,j) in enumerate(labels):
        _,v,l,r=ts[ti]
        if j>=6: l,r=r,l
        g.add_edges_from(((h,x),(h,y)) for x,y in v.edges)
        sides.append((l,r,P[j%6]))
    for h,(l,r,p) in enumerate(sides):
        prev=(h-1)%len(labels)
        for i in range(3): g.add_edge((prev,sides[prev][1][p[i]]),(h,l[i]))
    assert nx.is_connected(g) and set(dict(g.degree()).values())=={3}
    return g

def unlimited(g):
    vs=sorted(g); nb=[[vs.index(w) for w in g[v]] for v in vs]
    N=len(vs); col=[-1]*N; seen=[0]*(N+1)
    def rec(k,nc):
        seen[k]+=1
        if k==N: return col.copy()
        v=max((i for i in range(N) if col[i]<0),
              key=lambda i:(sum(sum(col[x]>=0 for x in nb[j])==2 for j in nb[i]),
                            sum(col[x]>=0 for x in nb[i]),-i))
        banned={col[j] for j in nb[v]}
        for c in range(nc+1):
            if c in banned: continue
            col[v]=c
            if all(any(col[x]<0 for x in nb[j]) or len({col[x] for x in nb[j]})==2 for j in nb[v]):
                ans=rec(k+1,max(nc,c+1))
                if ans is not None: return ans
            col[v]=-1
        return None
    return rec(0,0),seen

children={}; leaves=[]; steps=0
while todo and elapsed()<271:
    i,j,k,mult=todo.pop(); steps+=1
    if prod(groups[i],groups[j])&gt[k]:
        wt=mult*weights[i]*weights[j]*weights[k]
        outstanding-=wt; covered+=wt
        continue
    ids=[i,j,k]; pos=max(range(3),key=lambda h:len(members[ids[h]]))
    if len(members[ids[pos]])==1:
        leaves.append((i,j,k,mult))
    else:
        for t in splitgroup(ids[pos]):
            v=ids.copy(); v[pos]=t; todo.append((*v,mult))
print('AFTER REFINEMENT: proved',covered,'of',W**3,'unresolved',outstanding,
      'pending blocks',len(todo),'leaf blocks',len(leaves),'steps',steps,'time',elapsed(),flush=True)
if leaves:
    for i,j,k,mult in leaves:
        for labels in I.product(*(ex[members[h][0]] for h in (i,j,k))):
            if elapsed()>278: break
            g=graph(labels); sl,_=solver((None,g,(),()))
            ok=sl.solve(); sl.delete()
            if ok:
                covered+=mult; outstanding-=mult
            else:
                print('FOUR FAILURE',[(ts[ti][0],j) for ti,j in labels],flush=True)
                c,counts=unlimited(g)
                print('unrestricted in sorted (tile,vertex) order',c,'branch counts',counts,flush=True)
                if c is not None: raise SystemExit
        if elapsed()>278: break
    print('post-direct-SAT certified four',covered,'unresolved/not four',outstanding,flush=True)

# For arbitrary lengths a product containing any whole group relation
# can replace its two factors. Every cyclic word must have a reducible
# adjacency if the directed graph of nonreducing pairs is acyclic.
if not outstanding and elapsed()<263:
    base=groups[:G]
    minima=[]
    for a in sorted(base,key=int.bit_count):
        if not any(a&b==b for b in minima): minima.append(a)
    exceptions=nx.DiGraph(); done=0
    for j,b in enumerate(base):
        if elapsed()>284: break
        for i,a in enumerate(base):
            v=prod(a,b)
            if not any(v&h==h for h in minima): exceptions.add_edge(i,j)
        done+=1
    print('pair reduction: columns',done,'/',G,'nondominated kernels',len(minima),
          'nonreducing directed pairs',exceptions.number_of_edges(),
          'acyclic on checked pairs',nx.is_directed_acyclic_graph(exceptions),'time',elapsed(),flush=True)
```
