```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from time import monotonic
import base64, hashlib, zlib
import networkx as nx
import numpy as np

# Extend the six-cycle tier to every marked forest in (7,7,2,13).
# Work after contracting the diagonal: z is high row 7 and high column 7.
start = monotonic()
pc = np.array([i.bit_count() for i in range(256)], dtype=np.int16)
a = np.arange(256)
sub = (a[:, None] >> np.arange(8)) & 1
states = [(u,b) for u in range(256) for b in range(128)
          if not u&b and (127&~(u|b)).bit_count() <= 2]
us,bs = np.array(states).T
omitted = pc[127&~(us|bs)]
base = np.empty((len(states),256), dtype=np.int16)
flags = np.empty_like(base)
for s,(u,b) in enumerate(states):
    # Number of eligible cells from row subset a into each ordinary column.
    counts = np.where((b>>np.arange(7))&1, pc[a&~u,None], pc[a,None])-sub[:,:7]
    assert counts.min() >= 0
    base[s] = np.minimum(counts,3).sum(1)
    flags[s] = (counts>=3) @ (1<<np.arange(7))

@lru_cache(None)
def hit(t):
    # Minimum number of light endpoints in B, over all eligible placements
    # and all B with fixed high shore U and fixed number of omitted Q's.
    # Sentinel 3 means no completion. For a two-edge matching, the two
    # sides can avoid a light crossing iff their minimum hits sum to <=2.
    assert sum(t)==19
    slack = base - (sub @ np.array(t))
    valid = np.flatnonzero(slack.min(1)>=0)
    sl,fl = slack[valid],flags[valid]
    ans = np.full((256,3),3,dtype=np.int8)
    for i,j in combinations(range(7),2):
        m=(1<<i)|(1<<j)
        sv=valid[np.all(pc[fl&m]<=sl,axis=1)]
        np.minimum.at(ans,(us[sv],omitted[sv]),pc[bs[sv]&m])
    return ans

def packing(E,dom):
    d=list(map(int,dom))
    groups=[(k,[i for i,e in enumerate(E) if e[k]==v]) for k in (0,1) for v in range(8)]
    while all(d):
        changed=False
        for k,g in groups:
            if len(g)<2: continue
            mn=[(d[e]&-d[e]).bit_length()-1 if k else 14-d[e].bit_length() for e in g]
            room=10+len(g)-sum(mn)
            if room<0: return False
            for e,m in zip(g,mn):
                stop=m+room
                mask=(1<<(stop+1))-1 if k else ~((1<<max(0,13-stop))-1)
                new=d[e]&mask
                if not new: return False
                if new!=d[e]:
                    d[e]=new
                    changed=True
        if not changed: return True
    return False

def canon(g,color,marks):
    def rec(i,par):
        return str(color[i])+('z' if i in marks else 'a')+'('+''.join(
            sorted(rec(j,i) for j in g[i] if j!=par))+')'
    return min(rec(i,None) for i in g)

trees=[]
for n in range(1,10):
    for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        deg=dict(g.degree())
        if n>1 and n+sum(d==1 for d in deg.values())>11: continue
        if max(deg.values())>4: continue
        old=nx.bipartite.color(g) if n>1 else {0:0}
        seen=set()
        for flip in range(2):
            c={i:v^flip for i,v in old.items()}
            key=canon(g,c,())
            if key in seen: continue
            seen.add(key)
            R=sorted(i for i in g if not c[i])
            C=sorted(i for i in g if c[i])
            es=tuple((a,b) for a,i in enumerate(R) for b,j in enumerate(C) if g.has_edge(i,j))
            sig={(a,b):canon(g,c,{R[a] if a>=0 else None,C[b] if b>=0 else None})
                 for a in range(-1,len(R)) for b in range(-1,len(C))}
            trees.append((n,len(R),len(C),es,sig))

def generate():
    for idx in combinations_with_replacement(range(len(trees)),3):
        F=[trees[i] for i in idx]
        if sum(t[1] for t in F)!=8 or sum(t[2] for t in F)!=8: continue
        E=[]; R=[]; C=[]
        for k,(n,nr,nc,es,_) in enumerate(F):
            E.extend((i+len(R),j+len(C)) for i,j in es)
            R.extend((k,i) for i in range(nr))
            C.extend((k,j) for j in range(nc))
        assert len(E)==13
        dr=Counter(i for i,j in E); dc=Counter(j for i,j in E)
        d=[sum(1<<x for x in range(2+(dr[i]==1),12-(dc[j]==1))) for i,j in E]
        if not packing(E,d): continue
        seen=set()
        for i,(r,ri) in enumerate(R):
            for j,(c,cj) in enumerate(C):
                if (i,j) in E: continue
                key=tuple(sorted(t[4][ri if k==r else -1,cj if k==c else -1]
                                 for k,t in enumerate(F)))
                if key in seen: continue
                seen.add(key)
                rs=sorted(set(range(8))-{i},key=lambda u:(dr[u],u))+[i]
                cs=sorted(set(range(8))-{j},key=lambda v:(dc[v],v))+[j]
                es=tuple(sorted((rs.index(u),cs.index(v)) for u,v in E))
                yield tuple(sorted(t[0] for t in F)),r==c,es

def domains(E):
    cross=np.zeros((256,256),dtype=np.int16)
    row=np.zeros((8,256),dtype=np.int16)
    for e,(i,j) in enumerate(E):
        row[i]+=(32+e)*sub[:,j]
    for i in range(8):
        b=1<<i
        cross[b:2*b]=cross[:b]+row[i]
    u,v=np.nonzero((cross>=32)&(cross<32+len(E)))
    ok=(u&v&128)==0
    u,v=u[ok],v[ok]
    e=cross[u,v]-32
    zsep=((u|v)&128)==0
    Q,P=[hit(tuple(4-sum(x[k]==i for x in E) for i in range(8))) for k in (0,1)]
    dom=np.zeros(len(E),dtype=np.int32)
    for oq in range(3):
        for op in range(3-oq):
            x=pc[u]+7-pc[v&127]-op
            ok=((oq+op+zsep.astype(int)==2)&(x>=2)&(x<=11)
                &(Q[u,oq]+P[v,op]<=2))
            np.bitwise_or.at(dom,e[ok],1<<x[ok])
    return dom

stat=Counter(); survivors=[]
for shape,same,E in generate():
    dom=domains(E)
    stage='empty' if not all(dom) else 'pass' if packing(E,dom) else 'sizes'
    stat[shape,'same' if same else 'different',stage]+=1
    if stage=='pass':
        survivors.append(sum(1<<(8*i+j) for i,j in E))
print("profile (7,7,2,13), color-preserving marked-forest orbits",sum(stat.values()),
      "outcomes",dict(sum((Counter({k[2]:v}) for k,v in stat.items()),Counter())),
      "seconds",round(monotonic()-start,2))
for shape in sorted({k[0] for k in stat}):
    print(shape,{(mark,result):v for (sh,mark,result),v in stat.items() if sh==shape})
assert len(set(survivors))==len(survivors)
raw=b''.join(m.to_bytes(8,'little') for m in sorted(survivors))
enc=base64.b85encode(zlib.compress(raw,9)).decode()
print("surviving normalized forests: uint64 little-endian, bit 8*i+j, both z indices 7;",
      "count",len(survivors),"sha256",hashlib.sha256(raw).hexdigest(),
      "b85(zlib)",enc if len(enc)<18000 else "(too long)")
```
