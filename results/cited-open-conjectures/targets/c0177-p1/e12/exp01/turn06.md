```python
import base64, itertools as it, zlib, random
from collections import Counter
import networkx as nx
import numpy as np

# Eliminate the eight bare vertices exactly. Each surviving witness gives a
# rectangle: the two expanded pieces independently satisfy a port contract.
# Use distance one internally between distinct ports as a safe lower bound.
P = nx.petersen_graph()
N = [sorted(P[i]) for i in P]
def rectangles(v):
    sites = (0,v)
    bare = sorted(set(P)-set(sites))
    G = nx.Graph()
    def end(x,y):
        return (x,N[x].index(y)) if x in sites else x
    for x,y in P.edges:
        G.add_edge(end(x,y),end(y,x))
    for x in sites:
        G.add_edges_from(it.combinations([(x,i) for i in range(3)],2))
    dist = dict(nx.all_pairs_shortest_path_length(G))
    ports = [(x,i) for x in sites for i in range(3)]
    def code(t): return (t[0]*3+t[1])*4+t[2]
    boxes=set()
    conflicts=[(i,j,dist[ports[i]][ports[j]]) for i in range(3) for j in range(3,6)
               if dist[ports[i]][ports[j]]<=2]
    rad=(1,1,2,3)
    for col in it.product(range(4),repeat=8):
        if any(col[i]==col[j] and dist[a][b]<=rad[col[i]]
               for i,a in enumerate(bare) for j,b in enumerate(bare[:i])):continue
        req=[]
        for p in ports:
            m,c,d=3,0,1  # no D on either expanded piece's ports
            for b,k in zip(bare,col):
                ell=dist[p][b]
                if k<2 and ell==1:m&=~(1<<k)
                if k==2:c=max(c,3-ell)
                if k==3:d=max(d,4-ell)
            req.append((m,c,d))
        # For adjacent sites include their direct join only. The other
        # distance-two pairs in G use a fictitious internal edge right at one
        # endpoint, so they are already handled by that endpoint's clearance.
        if P.has_edge(0,v):
            i=N[0].index(v);j=3+N[v].index(0)
            for s,t,u in it.product(range(4),range(3),range(1,3)):
                r=req.copy()
                for h,sign,cc,dd in ((i,s,t,u),(j,3^s,2-t,3-u)):
                    m,c,d=r[h];r[h]=(m&sign,max(c,cc),max(d,dd))
                boxes.add(tuple(map(code,r)))
        else:
            assert len(conflicts)==1 and conflicts[0][2]==2
            i,j,_=conflicts[0]
            for h in (i,j):
                r=req.copy();m,c,d=r[h];r[h]=(m,max(1,c),d)
                boxes.add(tuple(map(code,r)))
    return sorted(boxes)

# Exact piece profiles by admissible high sets, then all bipartition signs
# independently on low components that meet a port.
def profiles(g,v):
    p=sorted(g[v]); h=g.copy();h.remove_node(v)
    if not nx.is_connected(h):return None
    vs=sorted(h);n=len(vs);ix={x:i for i,x in enumerate(vs)}
    pp=[ix[x] for x in p]
    ds=dict(nx.all_pairs_shortest_path_length(h))
    ball=[[sum(1<<ix[y] for y in vs if ds[x][y]<=r) for x in vs] for r in range(4)]
    full=(1<<n)-1
    def packs(r):
        out=[]
        def rec(m,can):
            out.append((m,tuple(next((a for a in range(r) if ball[a][i]&m),r) for i in pp)))
            while can:
                b=can&-can;can^=b
                rec(m|b,can&~ball[r][b.bit_length()-1])
        rec(0,full)
        return out
    cs,ds_=packs(2),packs(3)
    adj=[m^(1<<i) for i,m in enumerate(ball[1])]
    pm=sum(1<<i for i in pp)
    cache={}
    def signs(low):
        if low in cache:return cache[low]
        left=low;arr=[0]
        while left:
            f=left&-left;a=f;b=0;even=True
            while f:
                ns=0
                while f:
                    q=f&-f;f^=q;ns|=adj[q.bit_length()-1]
                ns&=low
                if ns&(a if even else b):
                    cache[low]=[];return []
                f=ns&~(a|b);even=not even
                if even:a|=f
                else:b|=f
            left&=~(a|b)
            if (a|b)&pm:arr=[s|t for s in arr for t in (a&pm,b&pm)]
        cache[low]=arr;return arr
    sig=set()
    for c,cd in cs:
        for d,dd in ds_:
            if c&d:continue
            for s in signs(full^(c|d)):
                sig.add(tuple((0 if (c|d)>>i&1 else 1 if s>>i&1 else 2,cc,dc)
                              for i,cc,dc in zip(pp,cd,dd)))
    return sorted(sig)

g=nx.Graph()
for off,edges in [(0,"02 03 04 12 13 16 45 56"),(7,"02 03 04 14 15 16 23 56")]:
    g.add_edges_from((off+int(a),off+int(b)) for a,b in edges.split())
g.add_edges_from(zip((2,3,4,5,6),(9,10,12,11,13)))
h=nx.from_graph6_bytes(b"Qhe@G?????_H?G@WAGOD_AC`?K?")
bases=[nx.complete_graph(4),nx.complete_bipartite_graph(3,3),nx.circular_ladder_graph(3),P,g,h,
       nx.cubical_graph(),nx.circular_ladder_graph(5)]
for n in (10,12,14,16):
    for seed in range(4):
        t=nx.random_regular_graph(3,n,seed=n*1000+seed)
        if nx.is_connected(t):bases.append(t)
mats=[]
for bno,b in enumerate(bases):
    dels=range(len(b)) if bno in (4,5) else range(min(len(b),4))
    for v in dels:
        sig=profiles(b,v)
        if not sig:continue
        # Small Python integers are bitsets over the piece's possible profiles.
        M=[]
        for j in range(3):
            M.append([sum(1<<k for k,s in enumerate(sig) if not(s[j][0]&~(t//12))
                          and s[j][1]>=t//4%3 and s[j][2]>=t%4) for t in range(48)])
        for p in it.permutations(range(3)):mats.append([M[j] for j in p])
print("oriented sample",len(mats),flush=True)

for v in (1,2):
    boxes=rectangles(v)
    keys=sorted({b[:3] for b in boxes}|{b[3:] for b in boxes})
    acc={x:sum(1<<k for k,M in enumerate(mats) if M[0][x[0]]&M[1][x[1]]&M[2][x[2]]) for x in keys}
    bp={}
    for b in boxes:
        x,y=acc[b[:3]],acc[b[3:]]
        if x and y:bp.setdefault((x,y),b)
    print("sites",(0,v),"rectangles",len(boxes),"distinct local contracts",len(keys),
          "distinct nonempty rectangles on sample",len(bp),flush=True)
    full=(1<<len(mats))-1
    uncovered=[full]*len(mats);chosen=[]
    order=sorted(bp,key=lambda t:t[0].bit_count()*t[1].bit_count(),reverse=True)
    fail=False
    for i in range(len(mats)):
        while uncovered[i]:
            bit=uncovered[i]&-uncovered[i]
            match=next(((x,y) for x,y in order if x>>i&1 and y&bit),None)
            if match is None:
                print("NO D-free rectangle on sample",i,bit.bit_length()-1,flush=True)
                fail=True;break
            x,y=match
            chosen.append(bp[match])
            while x:
                k=x&-x;x^=k;uncovered[k.bit_length()-1]&=~y
        if fail:break
    print("covered ordered pairs",len(mats)**2-sum(x.bit_count() for x in uncovered),
          "total",len(mats)**2,"witness rectangles",len(chosen),flush=True)
    blob=bytes([t for b in chosen for t in b])
    print("BOXES",v,base64.b85encode(zlib.compress(blob,9)).decode(),flush=True)
```
