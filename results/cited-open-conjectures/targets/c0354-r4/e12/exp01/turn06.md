```python
from math import comb
from functools import cache
from hashlib import sha256
from collections import Counter
import networkx as nx
import numpy as np

@cache
def L(d,h):
    return sum(comb(d,i) for i in range(h+1))

@cache
def M(p,q,s):
    return 2**(s%2)*max(L(p+2*i,i)*L(q+2*j,j)
                         for i in range(s//2+1) for j in [s//2-i])

def heights(s):
    P=np.array([[(v>>(s-j)).bit_count() for j in range(s+1)]
                for v in range(1<<s)],dtype=np.int16)
    H=np.maximum.reduce([P[:,j,None]+P[None,:,j]-j for j in range(s+1)])
    return H,s-P[:,s,None]-P[None,:,s]+H

# Compute both mixed budgets without importing the earlier slack results.
# A prefix clique supplies a cap for each trace (or -1 for no row).
# The full product of the prefix and reversed-complement cap catalogues
# includes the pair of caps of every possible table.
def full_cap_max(s,p,q):
    N=1<<s
    H,Z=heights(s)
    rc=[(N-1)^int(f"{v:0{s}b}"[::-1],2) for v in range(N)]
    assert np.array_equal(Z,H[np.ix_(rc,rc)])
    V=[(u,a) for u in range(N) for a in range(s//2+1) if 2*a<=H[u,u]]
    g=nx.Graph()
    g.add_nodes_from(range(len(V)))
    for h,(u,a) in enumerate(V):
        g.add_edges_from((h,l) for l,(v,b) in enumerate(V[:h]) if a+b<=H[u,v])
    caps=[]
    for clique in nx.find_cliques(g):
        c=[-1]*N
        for h in clique:
            u,a=V[h]
            c[u]=max(c[u],a)
        caps.append(c)
    A=np.array([[L(p,a) for a in c] for c in caps],dtype=np.int64)
    B=np.array([[L(q,c[u]) for u in rc] for c in caps],dtype=np.int64)
    best=int((A@B.T).max())
    assert best==M(p,q,s)
    print("mixed budget",s,p,q,"prefix cliques",len(caps),"ordered pairs",len(caps)**2,"maximum",best)
    return best

mixed={(2,1):full_cap_max(3,5,3),(1,1):full_cap_max(5,3,3)}
ij=[(h-j,j) for h in range(4) for j in range(h+1)]
def coefficient(i,j):
    if i and j: return mixed[max(i,j),min(i,j)]
    if not (i or j): return 512
    # Frankl (1.1): one fixed coordinate, and the one-factor maximum
    # on the remaining coordinates, including its parity-free coordinate.
    h=i+j
    return 2*L(9,4-h)
bud=[coefficient(i,j) for i,j in ij]
assert bud==[512,260,260,92,72,92,20,16,16,20]
C=[tuple(comb(v,i) for i in range(4)) for v in range(767)]
pairs=[(p,q) for p in range(1,767) for q in range(1,p+1)
       if sum(z*C[p-1][i]*C[q-1][j] for z,(i,j) in zip(bud,ij))>M(p,q,9)]
assert len(pairs)==486
print("testing every first-filter survivor, without any proper-anchor assumption",len(pairs),flush=True)

H,Z=heights(9)
V=[(u,i,j) for u in range(512) for i in range(4) for j in range(4-i)
   if 2*i<=H[u,u] and 2*j<=Z[u,u]]
u,i,j=np.array(V).T
G=((i[:,None]+i>H[u[:,None],u])|(j[:,None]+j>Z[u[:,None],u])|
   ((u[:,None]==u)&(np.maximum(i[:,None],i)+np.maximum(j[:,None],j)>3)))
classes={}
for r,row in enumerate(np.packbits(G,axis=1)): classes.setdefault(row.tobytes(),[]).append(r)
cl=list(classes.values()); reps=[c[0] for c in cl]
G=G[np.ix_(reps,reps)]
N=len(G); deg=G.sum(axis=1).tolist()
adj=[int.from_bytes(row.tobytes(),"little") for row in np.packbits(G,axis=1,bitorder="little")]
assert N==1057 and sum(deg)==217602
def weights(p,q):
    return [sum(comb(p,V[h][1])*comb(q,V[h][2]) for h in c) for c in cl]

def mix(x):
    x &= 0xffffffff
    x=((x^(x>>16))*0x7feb352d)&0xffffffff
    x=((x^(x>>15))*0x846ca68b)&0xffffffff
    return x^(x>>16)

def greedy(w,r):
    h=[mix(a+12345*(r+1)) for a in range(N)]
    sk=[(deg[a],h[a]) if r%3==0 else (-w[a],deg[a],h[a]) if r%3==1
        else (deg[a]*100//(1+w[a]),h[a]) for a in range(N)]
    ok=[(-w[a],deg[a],h[a]) if r%4==0 else (-w[a],-deg[a],h[a]) if r%4==1
        else (deg[a],-w[a],h[a]) if r%4==2 else (-w[a],h[a]) for a in range(N)]
    order=sorted(range(N),key=ok.__getitem__)
    inv=[0]*N
    for a,b in enumerate(order): inv[b]=a
    packed=np.packbits(G[np.ix_(order,order)],axis=1,bitorder="little")
    masks=[int.from_bytes(row.tobytes(),"little") for row in packed]
    rem=[w[a] for a in order]
    active=sum(1<<a for a,z in enumerate(rem) if z); cert=[]
    for seed in sorted(range(N),key=sk.__getitem__):
        s=inv[seed]
        while rem[s]:
            vs=[s]; cand=masks[s]&active
            while cand:
                v=(cand&-cand).bit_length()-1
                vs.append(v); cand&=masks[v]
            z=min(rem[v] for v in vs)
            for v in vs:
                rem[v]-=z
                if rem[v]==0: active^=1<<v
            cert.append((tuple(order[v] for v in vs),z))
    return cert

def verify(w,cert):
    cover=[0]*N
    for c,z in cert:
        assert z>0
        seen=0
        for a in c:
            assert seen & ~adj[a]==0
            seen|=1<<a
            cover[a]+=z
    assert cover==w
    return sum(z for c,z in cert)

out=[]; fail=[]
for p,q in pairs:
    m=M(p,q,9); w=weights(p,q)
    best=sum(w)
    for r in range(1024 if (p,q)==(2,2) else 32):
        cert=greedy(w,r); total=sum(z for c,z in cert)
        best=min(total,best)
        if total<=m:
            assert total==verify(w,cert)
            out.append((p,q,r,total,m))
            break
    else:
        fail.append((p,q,best,m))
print("first-filter greedy exclusions",len(out),"remaining (p,q,best cover,M)",fail)
print("seed histogram",dict(sorted(Counter(r for p,q,r,total,m in out).items())))
print("smallest certificate margins",sorted((m-t,p,q,r,t,m) for p,q,r,t,m in out)[:12])
print("sha256 of p,q,r,cover,M CSV including final newline",
      sha256("".join(",".join(map(str,row))+"\n" for row in out).encode()).hexdigest())
```
