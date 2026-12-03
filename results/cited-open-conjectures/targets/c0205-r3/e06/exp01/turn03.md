```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import base64, json, zlib
import networkx as nx
import numpy as np

# Self-contained: the runner does not preserve modules between turns.
@lru_cache(None)
def trees(n):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    out = []
    for g in gs:
        col = nx.bipartite.color(g)
        out.append((tuple(tuple(g[v]) for v in range(n)),
                    tuple(col[v] for v in range(n)), tuple(nx.center(g))))
    return out

@lru_cache(None)
def weak(e,n):
    if not n: return ((),) if not e else ()
    return tuple((i,)+u for i in range(e+1) for u in weak(e-i,n-1))

def code(adj,lab,centers):
    def rec(i,p):
        return (*lab[i],tuple(sorted(rec(j,i) for j in adj[i] if j!=p)))
    return min(rec(i,-1) for i in centers)

@lru_cache(None)
def options(R,C,E,F,t):
    b=defaultdict(set)
    for n in range(1,10):
        for adj,col,centers in trees(n):
            for flip in range(2):
                side=[v^flip for v in col]
                I,J=([i for i in range(n) if side[i]==s] for s in (0,1))
                r,c=len(I),len(J)
                if r>R or c>C: continue
                for e in range(min(E,9-n)+1):
                    for f in range(min(F,9-n-e)+1):
                        for u,v in product(weak(e,r),weak(f,c)):
                            d=[1]*n
                            for i,x in zip(I+J,u+v): d[i]+=x
                            if any(len(adj[i])>3+d[i] for i in range(n)): continue
                            for p,z in product([-1]+(I if t else []),[-1]+(J if t else [])):
                                if p>=0 and z in adj[p]: continue
                                lab=[(side[i],d[i],int(i==p or i==z)) for i in range(n)]
                                b[r,c,e,f,int(p>=0),int(z>=0)].add(code(adj,lab,centers))
    return {k:tuple(sorted(v)) for k,v in b.items()}

def forests(a,b,t,q,c):
    R,C=b+t,a+t
    m=3*(a+b)+R+C-c-q
    target=(R,C,m-39-R,m-39-C,t,t)
    opts=options(R,C,target[2],target[3],t)
    keys=sorted(opts)
    def join(rem,n,lo,prev):
        if n==1:
            if rem>=lo:
                for tree in opts.get(rem,()):
                    if rem!=lo or tree>=prev: yield (tree,)
            return
        for k in keys:
            if k<lo or any(x>y for x,y in zip(k,rem)): continue
            left=tuple(y-x for x,y in zip(k,rem))
            if not n-1<=left[0]+left[1]<=9*(n-1): continue
            for tree in opts[k]:
                if k==lo and tree<prev: continue
                for rest in join(left,n-1,k,tree): yield (tree,)+rest
    yield from join(target,c,(),())

N=13
ALL=(1<<N)-1
def mask(it): return sum(1<<i for i in it)
def trans(rows): return [mask(i for i,row in enumerate(rows) if row>>j&1) for j in range(N)]

def instance(forest):
    adj=[]; side=[]; d=[]; z=[]; comps=[]
    def visit(tr,parent):
        i=len(adj); s,ex,mark,ch=tr
        adj.append([]); side.append(s); d.append(ex); z.append(mark)
        if parent>=0: adj[i].append(parent); adj[parent].append(i)
        for sub in ch: visit(sub,i)
    for tr in forest:
        start=len(adj); visit(tr,-1); comps.append(range(start,len(adj)))
    iso={side[i] for i,L in enumerate(adj) if not L}
    lb=[int(len(L)==1 and (d[i]==1 or (not any(z) and side[i] not in iso)))
        for i,L in enumerate(adj)]
    if any(sum(d[i]+lb[i] for i in T)>9 for T in comps): return None
    ids={}; phys=[]
    for i in range(len(adj)):
        name=-1 if z[i] else i
        phys.append(ids.setdefault(name,len(ids)))
    assert len(ids)==N
    out=[3]*N; inc=[3]*N; H=[0]*N; intervals=[]
    for T in comps:
        slack=9-sum(d[i]+lb[i] for i in T)
        for i in T:
            x=phys[i]
            (inc if side[i] else out)[x]=3+d[i]
            if side[i]: continue
            for j in adj[i]:
                y=phys[j]
                H[x]|=1<<y
                P={i}; todo=[i]
                while todo:
                    for w in adj[todo.pop()]:
                        if w!=j and w not in P: P.add(w); todo.append(w)
                lo=1+sum(d[w]+lb[w] for w in P)
                intervals.append((x,y,lo,lo+slack))
    assert sum(out)==sum(inc)
    return H,out,inc,intervals

pc=np.array([i.bit_count() for i in range(8192)],dtype=np.int16)
masks=np.arange(8192,dtype=np.int32)
us=[]; ws=[]
for i,j in combinations(range(N),2):
    rem=ALL^(1<<i)^(1<<j)
    u=rem
    while u:
        if 2<=u.bit_count()<=9: us.append(u); ws.append(rem^u)
        u=(u-1)&rem
US=np.array(us,dtype=np.int32); WS=np.array(ws,dtype=np.int32)
del us,ws
def domains(data):
    H,out,inc,edges=data
    I=trans(H)
    F=[mask(j for j in range(N) if i!=j and (out[i]==3 or inc[j]==3)) for i in range(N)]
    Fi=trans(F)
    nr=[d-h.bit_count() for d,h in zip(out,H)]
    nc=[d-h.bit_count() for d,h in zip(inc,I)]
    if any(d>f.bit_count() for d,f in zip(nr+nc,F+Fi)): return 'base-degree',{},0
    br=np.zeros(8192,dtype=np.int32); bc=br.copy()
    once=br.copy(); twice=br.copy()
    for i in range(N):
        br|=(pc[F[i] & ~masks]<nr[i]).astype(np.int32)<<i
        bc|=(pc[Fi[i] & ~masks]<nc[i]).astype(np.int32)<<i
        sel=(masks&(1<<i))!=0
        twice[sel]|=once[sel]&H[i]
        once[sel]|=H[i]
    cross=once[US]&WS
    ok=(pc[cross]==1)&((twice[US]&WS)==0)&((br[WS]&US)==0)&((bc[US]&WS)==0)
    U=US[ok]; W=WS[ok]; Y=cross[ok]; size=pc[U]
    dom={}
    for x,y,lo,hi in edges:
        sel=(Y==1<<y)&((U&(1<<x))!=0)&(size>=lo)&(size<=hi)
        dom[x,y]=(U[sel],W[sel])
    empty=sum(not len(u) for u,w in dom.values())
    if empty: return 'empty-domain',dom,empty

    # If two arcs share a head (tail), their U (W) masks must be disjoint.
    # allowed[M] is true iff a current mask is contained in M.
    pairs=[(e,f,0 if e[1]==f[1] else 1) for e in dom for f in dom
           if e!=f and (e[1]==f[1] or e[0]==f[0])]
    while True:
        changed=False
        for e,f,shore in pairs:
            allowed=np.zeros(8192,dtype=bool); allowed[dom[f][shore]]=True
            for i in range(N):
                v=allowed.reshape(-1,2,1<<i)
                v[:,1,:]|=v[:,0,:]
            keep=allowed[ALL^dom[e][shore]]
            if not np.all(keep):
                if not np.any(keep): return 'disjoint-domain',dom,0
                dom[e]=tuple(g[keep] for g in dom[e]); changed=True
        if not changed: return 'live',dom,0

live=[]
profiles=[(5,8,0,3,2),(6,7,0,3,2),(6,7,0,4,2),(6,7,0,3,3),(6,6,1,2,2)]
for p in profiles:
    stat=Counter(); eh=Counter(); sizes=[]
    for idx,forest in enumerate(forests(*p)):
        data=instance(forest)
        if data is None: stat["leaf"]+=1; continue
        reason,dom,empty=domains(data)
        stat[reason]+=1
        if empty: eh[empty]+=1
        if reason=="live":
            live.append((p,idx,data))
            sizes.append(min(len(u) for u,w in dom.values()))
    print(p,"orbit count",sum(stat.values()),"first rejection",dict(stat),
          "empty-edge histogram",sorted(eh.items()),"live minimum-domain histogram",
          sorted(Counter(sizes).items()),flush=True)
blob=zlib.compress(json.dumps(live,separators=(',',':')).encode(),9)
print("Live instances (zlib, base85, JSON [profile, canonical orbit index, [H row masks, outdegree, indegree, [tail,head,minU,maxU] edges]])",len(live))
print(base64.b85encode(blob).decode())
```
