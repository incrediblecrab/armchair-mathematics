```python
import itertools as I, time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start=time.monotonic()
P=list(I.permutations(range(3)))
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
    ports=[(11,8,10,9),(22,20,21,23)]+[tuple(o+x for x in (9,8,7,6)) for o in (24,34,44)]
    for i,j in I.combinations(range(5),2): M.add_edge(ports[i][j-1],ports[j][i])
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
    nb=[[ix[w] for w in g[v]] for v in vs]+[[] for j in range(6)]
    ends=tuple(z for j,v in enumerate(l) for z in (n+j,ix[v]))+tuple(
        z for j,v in enumerate(r) for z in (ix[v],n+3+j))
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
    d={};return tuple(d.setdefault(x,len(d)) for x in a)
def perm(s,p): return tuple(s[2*i+j] for i in p for j in (0,1))
def sw(s): return tuple(s[i^1] for i in range(6))
def bits(a): return int.from_bytes(np.packbits(a.ravel(),bitorder='little').tobytes(),'little')
def unpack(z,n): return np.unpackbits(np.frombuffer(z.to_bytes((n+7)//8,'little'),np.uint8),bitorder='little')[:n]
# Three alphabets of directed wire colours: a cyclic permutation, its
# inverse, and a bidirectional perfect matching. Mixed alphabets across
# different seams are allowed, with no change of palette in composition.
S=sorted({sum(w,()) for f in [(1,2,3,0),(3,0,1,2),(1,0,3,2)]
          for w in I.product([(i,f[i]) for i in range(4)],repeat=3)})
keys={}; ix=[]
for a,b in I.product(S,repeat=2):
    k=canon(a+b); ix.append(keys.setdefault(k,len(keys)))
n=len(S); ix=np.array(ix,np.int32).reshape(n,n); K=len(keys)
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
ts=tiles(); U=Counter(); exemplar={}
print('states, joint orbits, tiles:',n,K,len(ts),flush=True)
for ti,t in enumerate(ts):
    sl,e=solver(t)
    ass=(patterns+(np.array(e,dtype=np.int32)*4+1)).tolist()
    z=np.fromiter((sl.solve(assumptions=q) for q in ass),np.uint8,count=K)
    sl.delete()
    for j,row in enumerate(z[maps]):
        a=bits(row); U[a]+=1; exemplar.setdefault(a,(ti,j))
    if (ti+1)%250==0: print('tables',ti+1,round(time.monotonic()-start,1),flush=True)
print('distinct oriented matrices',len(U),'empty',U[0],flush=True)

# Form a disjoint cover by classes. Each group's matrix is a subset
# of EVERY member. Never infer a genuine failure from a failed kernel.
groups=[]; members=[]; floors=[]
for a in sorted(U,key=lambda x:(x.bit_count(),x)):
    size=a.bit_count()
    best=-1; score=-1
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
print('groups',len(groups),'weights',sorted(weights,reverse=True)[:30],
      'kernel sizes',sorted(a.bit_count() for a in groups)[:30],flush=True)

def transpose(a): return bits(unpack(a,K)[tr])
UT={a:transpose(a) for a in U}
gt=[transpose(a) for a in groups]
badpairs=Counter(); expair=[]
for i,a in enumerate(groups):
    for j,b in enumerate(gt):
        if a&b: continue
        for x,y in I.product(members[i],members[j]):
            if x&UT[y]: continue
            badpairs[tuple(ts[exemplar[z][0]][0][0] for z in (x,y))]+=U[x]*U[y]
            if len(expair)<8: expair.append(tuple((ts[exemplar[z][0]][0],exemplar[z][1]) for z in (x,y)))
print('unresolved ordered pairs after exact restricted-domain products',sum(badpairs.values()),
      'of',sum(weights)**2,'types',dict(badpairs),'examples',expair,flush=True)

# For each class product project all possible ordered endpoints back
# to their joint palette orbit. Testing against the transposed third
# factor only asks for ONE matching pair, so existential projection
# here is exact even if the intermediate domain lacks palette symmetry.
gm=[unpack(a,K)[ix].astype(bool) for a in groups]
fail=[]; bad3=0
for i,a in enumerate(gm):
    for j,b in enumerate(gm):
        prod=a@b
        on=np.zeros(K,np.uint8); on[ix[prod]]=1
        z=bits(on)
        for k,c in enumerate(gt):
            if not z&c:
                bad3+=weights[i]*weights[j]*weights[k]
                fail.append((i,j,k))
print('unresolved group triples',len(fail),'of',len(groups)**3,
      'represented ordered rings',bad3,'of',sum(weights)**3,flush=True)
print('sample unresolved groups, with sizes and first members:',
      [[(weights[j],ts[exemplar[members[j][0]][0]][0],exemplar[members[j][0]][1]) for j in f] for f in fail[:8]],
      'seconds',round(time.monotonic()-start,1),flush=True)
```
