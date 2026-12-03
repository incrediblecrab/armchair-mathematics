```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from time import monotonic
import networkx as nx
import numpy as np

# Work before diagonal contraction: enumerate entire mixed-block margin classes,
# not random completions. A sole-entry rectangle has 13 row+column vertices.
start = monotonic()
pc = np.array([i.bit_count() for i in range(256)], dtype=np.int16)
aa = np.arange(256)
sub = (aa[:,None] >> np.arange(8)) & 1
remain = pc[aa[None,:] & (255 ^ aa[:,None])]
patterns = [
    ('2K2',(0,1),(0,1)),
    ('3K2',(0,1,2),(0,1,2)),
    ('fork+edge',(0,0,1),(0,1,2)),
    ('dual-fork+edge',(0,1,2),(0,0,1)),
    ('P4',(0,0,1),(0,1,1))]
compat = np.zeros((256,256),dtype=bool)
for i in range(8):
    for j in range(8):
        if not i&j:
            compat |= ((aa[:,None]>>i)&1).astype(bool) & ((aa>>j)&1).astype(bool)

@lru_cache(None)
def feasibility(t,pat):
    # For U high rows, b low columns: bit m means the mixed block is
    # completable with U x B empty, |B|=b, and incident light-edge mask m.
    d = tuple(4-pat.count(i) for i in range(7))
    assert sum(t)==sum(d)
    need = sub @ np.array(t)
    h = max(pat)+1
    ans = np.zeros((256,8),dtype=np.uint16)
    for ep in range(1<<h):
        mask = sum(1<<j for j,v in enumerate(pat) if ep>>v&1)
        for extra in range(8-h):
            B = ep | (((1<<extra)-1)<<h)
            # Flow inequalities for every subset T of high rows; a column
            # receives at most min(d_j, |T|), or min(d_j, |T\U|) inside B.
            inside = np.array([sum(min(s,d[j]) for j in range(7) if B>>j&1) for s in range(9)])
            outside = np.array([sum(min(s,d[j]) for j in range(7) if not B>>j&1) for s in range(9)])
            ok = np.all(inside[remain] + outside[pc] >= need,axis=1)
            ans[ok,B.bit_count()] |= 1<<mask
    return ans

def canon(g,colors,marks):
    def rec(i,par):
        tag = str(colors[i])+('z' if i in marks else 'a')
        return tag+'('+''.join(sorted(rec(j,i) for j in g[i] if j!=par))+')'
    return min(rec(i,None) for i in g)

trees = []
for m in range(1,10):
    for g in ([nx.empty_graph(1)] if m==1 else nx.nonisomorphic_trees(m)):
        if m>1 and m+sum(d==1 for i,d in g.degree())>11: continue
        c0 = nx.bipartite.color(g) if m>1 else {0:0}
        seen=set()
        for flip in range(2):
            c={i:v^flip for i,v in c0.items()}
            key=canon(g,c,())
            if key in seen: continue
            seen.add(key)
            rows=sorted(i for i in g if not c[i])
            cols=sorted(i for i in g if c[i])
            if max(len(rows),len(cols))>5 or max(dict(g.degree()).values())>4: continue
            edges=tuple((a,b) for a,i in enumerate(rows) for b,j in enumerate(cols) if g.has_edge(i,j))
            sig={(a,b):canon(g,c,{i for i in (rows[a] if a>=0 else None,
                                               cols[b] if b>=0 else None) if i is not None})
                 for a in range(-1,len(rows)) for b in range(-1,len(cols))}
            trees.append((m,len(rows),len(cols),edges,sig,max(dict(g.degree()).values())))

def packing(E,lo,hi):
    lo=list(lo); hi=list(hi)
    groups=[[i for i,p in enumerate(E) if p[k]==v] for k in (0,1) for v in range(8)]
    while all(l<=h for l,h in zip(lo,hi)):
        moved=False
        for g,G in enumerate(groups):
            if len(G)<2: continue
            if g>=8:
                room=10+len(G)-sum(lo[i] for i in G)
                if room<0: return False
                for i in G:
                    z=min(hi[i],lo[i]+room)
                    if z!=hi[i]: hi[i]=z; moved=True
            else:
                room=10+len(G)-sum(13-hi[i] for i in G)
                if room<0: return False
                for i in G:
                    z=max(lo[i],hi[i]-room)
                    if z!=lo[i]: lo[i]=z; moved=True
        if not moved: return True
    return False

def forests(h):
    for ids in combinations_with_replacement(range(len(trees)),16-h):
        pieces=[trees[i] for i in ids]
        if sum(t[1] for t in pieces)!=8 or sum(t[2] for t in pieces)!=8: continue
        E=[]; rows=[]; cols=[]
        for k,(_,a,b,edges,_,_) in enumerate(pieces):
            E += [(i+len(rows),j+len(cols)) for i,j in edges]
            rows += [(k,i) for i in range(a)]
            cols += [(k,j) for j in range(b)]
        dr=Counter(i for i,j in E); dc=Counter(j for i,j in E)
        if not packing(E,[2+(dr[i]==1) for i,j in E],[11-(dc[j]==1) for i,j in E]): continue
        seen=set()
        for i,(r,ri) in enumerate(rows):
            for j,(c,cj) in enumerate(cols):
                if (i,j) in E: continue
                opened6=(r==c and pieces[r][0]==6 and pieces[r][5]==2 and dr[i]==dc[j]==1)
                if h==13 and not opened6: continue
                sig=tuple(sorted(t[4][ri if k==r else -1,cj if k==c else -1]
                                 for k,t in enumerate(pieces)))
                if sig in seen: continue
                seen.add(sig)
                family=('C6' if opened6 else 'joined' if r!=c else 'cycle',
                        tuple(sorted(t[0] for t in pieces)))
                yield family,tuple(E),(i,j)

def domains(E,z,patlist):
    H=E+(z,)
    dr=Counter(i for i,j in H); dc=Counter(j for i,j in H)
    r=sorted(range(8),key=dr.get) if len(dr)==8 else sorted(range(8),key=lambda i:dr[i])
    c=sorted(range(8),key=dc.get) if len(dc)==8 else sorted(range(8),key=lambda j:dc[j])
    tq=tuple(5-dr[i] for i in r); tp=tuple(5-dc[j] for j in c)
    # A single heavy entry encodes 32+index, two or more encode at least 64.
    byrow=np.zeros((8,256),dtype=np.int16)
    for e,(i,j) in enumerate(H):
        byrow[r.index(i)] += (32+e)*sub[:,c.index(j)]
    cross=np.zeros((256,256),dtype=np.int16)
    for i in range(8):
        b=1<<i
        cross[b:b+b]=cross[:b]+byrow[i]
    u,v=np.nonzero((cross>=32)&(cross<32+len(E)))
    eid=cross[u,v]-32
    for name,p,q in patlist:
        Q,P=feasibility(tq,q),feasibility(tp,p)
        lo=np.full(len(E),13); hi=np.zeros(len(E),dtype=int)
        for x in range(2,12):
            m=x-pc[u]; n=13-x-pc[v]
            ix=np.flatnonzero((m>=0)&(m<=7)&(n>=0)&(n<=7))
            ok=compat[Q[u[ix],n[ix]],P[v[ix],m[ix]]]
            es=np.unique(eid[ix[ok]])
            lo[es]=np.minimum(lo[es],x); hi[es]=x
        yield name,('empty' if (lo>hi).any() else 'packed' if packing(E,lo,hi) else 'size-fail')

for h in (13,14):
    cases=list(forests(h))
    print("h",h,"forest/diagonal orbits entering rectangle test",
          dict(Counter(f for f,E,z in cases)),flush=True)
    stats=Counter(); survivors=defaultdict(list)
    for idx,(family,E,z) in enumerate(cases):
        for name,result in domains(E,z,patterns[:1] if h==13 else patterns[1:]):
            stats[family,name,result]+=1
            if result=='packed':
                survivors[family,name].append((E,z))
        if monotonic()-start>250:
            print("time bound at",idx+1,"of",len(cases),flush=True)
            break
    for fam in sorted({k[0] for k in stats}):
        print(fam,{(n,s):v for (f,n,s),v in stats.items() if f==fam},flush=True)
    for key,vals in survivors.items():
        print("surviving placements",key,len(vals),"first two",vals[:2],flush=True)
    print("elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>250: break
```
