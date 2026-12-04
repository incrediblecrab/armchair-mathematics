```python
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np

# Reopen the critical roots under ALL path parities, not just odd paths.
# Test the two roots with the smallest packing intercept first.
cases = [
("13.7","06 08 0a 0c 12 13 19 1b 23 27 2b 34 37 45 4a 56 59 69 6c 78 7a 8a 8c 9b bc"),
("14.1","03 06 08 09 19 1b 1c 1d 27 28 2a 2b 34 37 3a 45 46 4d 56 59 5d 69 78 7a 8b ac bc cd"),
("13.1","06 08 0c 12 19 1a 1b 1c 23 27 2a 2b 34 37 3b 45 4b 56 59 69 6c 78 7a 8a 9c"),
("13.2","06 08 0c 12 19 1a 1c 23 27 2a 34 37 3b 45 4b 56 59 69 6c 78 7a 7b 8a 8b 9c"),
("13.3","06 08 0b 0c 12 19 1a 1c 23 27 2a 34 37 3b 45 4b 56 59 69 6c 78 7a 8a 8b 9c"),
("13.4","01 06 08 09 0c 12 18 19 1b 27 28 2b 34 3a 3b 3c 45 4b 56 59 69 6c 78 7a ac"),
("13.5","01 06 08 09 0c 12 18 19 23 27 28 34 37 3b 45 4b 56 59 69 6c 78 7a 7b ab ac"),
("13.6","06 08 0a 0c 12 18 19 1c 23 27 28 34 37 3b 45 4b 56 59 69 6c 7a 7b 8a 9c ab"),
("14.2","03 08 0b 0c 12 14 19 1d 27 28 2a 37 3a 3d 45 4b 4d 56 59 5b 69 6b 6c 78 7a 8c 9c ad"),
("14.3","01 03 04 06 08 12 19 1b 1d 27 28 2b 37 38 3a 45 46 4c 56 59 5d 69 78 7b 9d ab ac cd"),
("14.4","04 06 09 0a 0c 13 15 1b 1d 28 29 2b 34 37 3b 45 46 4c 56 5d 6d 78 7a 7c 89 8a 9d ac"),
("14.5","06 08 0a 0c 12 14 19 1a 27 28 2d 37 3b 3c 3d 45 49 4d 56 59 5b 6a 6b 78 7d 8c 9a bc")
]
pc = np.fromiter((i.bit_count() for i in range(65536)),np.int8)
def pop(x):
    return pc[x & 65535]+pc[x>>16]

def subxor(g):
    out = np.zeros(1<<len(g),np.int32)
    for i,mask in enumerate(g):
        out[1<<i:2<<i] = out[:1<<i]^mask
    return out

def inspect(name,text):
    original = sorted(tuple(int(s,16) for s in e) for e in text.split())
    G = nx.Graph(original)
    n,m = len(G),len(original)
    tree = sorted(tuple(sorted(e)) for e in nx.dfs_edges(G,source=0))
    E = tree+sorted(set(original)-set(tree))
    assert len(tree)==n-1
    full = (1<<m)-1
    planar,emb = nx.check_planarity(G)
    assert planar
    face = {}
    nf = 0
    for u,v in E:
        for i,j in ((u,v),(v,u)):
            if (i,j) not in face:
                f = emb.traverse_face(i,j)
                for x,y in zip(f,f[1:]+f[:1]):
                    face[x,y] = nf
                nf += 1
    keep = (1<<(nf-1))-1
    gen = [((1<<face[u,v]) ^ (1<<face[v,u])) & keep for u,v in E]
    dist = np.full(keep+1,100,np.int8)
    dist[0] = 0
    si = np.arange(keep+1,dtype=np.int32)
    for g in gen:
        np.minimum(dist,1+dist[si^g],out=dist)

    cuts = subxor([sum(1<<i for i,e in enumerate(E) if v in e) for v in range(n-1)])
    eq = full ^ cuts
    h = np.full(len(cuts),n-m,np.int8)
    for v in range(n-1):
        h[1<<v:2<<v] = h[:1<<v]+G.degree(v)-2
    # Blockwise exact Hamming distance transform. The low bits include a
    # spanning tree, so all seed positions are distinct in every block.
    w = 17
    block = 1<<w
    positions,hi = eq & (block-1),eq>>w
    assert len(np.unique(positions))==len(eq)
    slo,shi = subxor(gen[:w]),subxor(gen[w:])
    constant = int(slo[-1]^shi[-1])
    ah = np.abs(h)
    values = np.empty(block,np.int8)
    parts = []
    for z in range(len(shi)):
        values.fill(100)
        values[positions] = pop(hi ^ z)-ah
        for i in range(w):
            q = values.reshape(-1,2,1<<i)
            x,y = q[:,0,:],q[:,1,:]
            np.minimum(x,1+y,out=x)
            np.minimum(y,1+x,out=y)
        I = np.flatnonzero(values>=2).astype(np.int32)
        d = values[I]
        syn = (constant ^ shi[z]) ^ slo[I]
        tau = dist[syn]
        assert np.all(tau>=d)
        ok = 7*(tau-d)<=m-n-2*d-2
        if ok.any():
            parts.append(np.stack((I[ok]+(z<<w),16*syn[ok]+d[ok]),axis=1))
    if not parts:
        print(name,"all",1<<m,"profiles pruned immediately",flush=True)
        return
    pairs = np.concatenate(parts)
    pairs = pairs[np.argsort(pairs[:,1])]
    ei = {e:i for i,e in enumerate(E)}
    short = []
    def walk(path,R):
        u = path[-1]
        for v in G[u]:
            bit = 1<<ei[tuple(sorted((u,v)))]
            if v==path[0] and len(path)>=3 and path[1]<u:
                short.append(R|bit)
            elif v>path[0] and v not in path and len(path)<8:
                walk(path+[v],R|bit)
    for v in G:
        walk([v],0)
    short.sort(key=lambda c:(c.bit_count(),c))
    initial,margin,methods = Counter(),Counter(),Counter()
    unresolved = []
    for group in np.split(pairs,1+np.flatnonzero(np.diff(pairs[:,1]))):
        B = group[:,0]
        syndrome,d = divmod(int(group[0,1]),16)
        tau = int(dist[syndrome])
        initial[d,tau-d] += len(B)
        b0 = int(B[0])
        oddmask = full ^ b0
        # The union R of t edge-disjoint odd cycles has tau_R>=t.
        # All profiles in this syndrome have identical odd core cycles.
        def bound(R,t):
            return (n+pop(B & (full^R))-R.bit_count()+7*t-5*d+1)//2
        R,t = 0,0
        lb = np.full(len(B),-100,np.int16)
        for c in short:
            if c & R or not ((c & oddmask).bit_count()%2):
                continue
            R |= c
            t += 1
            if t>=d:
                lb = np.maximum(lb,bound(R,t))
                if (lb>=0).all() or t==tau:
                    break
        methods["disjoint cycles"] += int((lb>=0).sum())
        if (lb<0).any():
            # Greedily thin paths while certifying the retained tau by
            # enumeration of cuts; no integral cycle packing is assumed.
            J = cuts ^ oddmask
            cost = pop(J)
            assert int(cost.min())==tau
            before = int((lb<0).sum())
            for target in range(tau,d-1,-1):
                for order in (range(m),reversed(range(m))):
                    score = cost.copy()
                    R = full
                    for i in order:
                        if np.any(J[score==target] & (1<<i)):
                            continue
                        R ^= 1<<i
                        score -= ((J>>i)&1).astype(np.int8)
                    assert int(pop(J & R).min())>=target
                    lb = np.maximum(lb,bound(R,target))
                    if (lb>=0).all():
                        break
                if (lb>=0).all():
                    break
            methods["additional by thinning"] += before-int((lb<0).sum())
        vals,counts = np.unique(lb,return_counts=True)
        margin.update(dict(zip(map(int,vals),map(int,counts))))
        for bb in B[lb<0]:
            b = int(bb)
            lex = sum(1<<original.index(e) for i,e in enumerate(E) if b & (1<<i))
            unresolved.append((lex,(n+b.bit_count()-d)//2,d,tau))
    print(name,"all parity profiles",1<<m,"first-prune survivors",sorted(initial.items()),
          "certificates",dict(methods),"all-k A-kd lower bounds",sorted(margin.items()),
          "unresolved",len(unresolved),unresolved[:6],flush=True)

start = monotonic()
for name,text in cases:
    if monotonic()-start>235:
        break
    inspect(name,text)
    print("elapsed",round(monotonic()-start,1),flush=True)
```
