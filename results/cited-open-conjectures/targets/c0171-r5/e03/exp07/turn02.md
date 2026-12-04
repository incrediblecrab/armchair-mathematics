```python
from itertools import product, combinations_with_replacement
from functools import cache
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import isqrt
import numpy as np

# Standard cube prefix chain and all its complements: the allowed distinct
# labels form C_(2d). Try EVERY multiplicity 1 or 2 (top unique), every
# same-label edge, and every upward parent choice, simultaneously for ALL d>=2.
# Orient both arms bottom->top. Relax equal arm lengths when computing a
# lower bound; an equal-length optimizing witness is an actual cube example.
S = 1 << 36
INF = 1 << 55
W = [0] + [isqrt(S*S // p) for p in range(1, 26)]
def cost(ps):
    return sum(W[p] for p in ps)

mat = defaultdict(list)
for k,w in product((1,2), repeat=2):
    for bits in product(range(2), repeat=k*w):
        edges = tuple((i,j) for i in range(k) for j in range(w) if bits[w*i+j])
        rows = tuple(sum(a==i for a,b in edges) for i in range(k))
        cols = tuple(sum(b==j for a,b in edges) for j in range(w))
        mat[rows,cols].append(edges)

@cache
def link(D, rows, E, cols):
    return min(((cost(ps),ps) for es in mat[rows,cols]
                for ps in [tuple(D[i]*E[j] for i,j in es)]), default=(INF,()))

# State of an internal bag: degree vector, counts down and up, internal
# edge products, contribution to cycle rank, and nonsingleton flag.
states = []
types = list(product(range(3),(1,2)))
for k in (1,2):
    for pairs in combinations_with_replacement(types,k):
        lo,up = zip(*pairs)
        for inside in range(k):
            D = tuple(l+u+inside for l,u in pairs)
            ps = (D[0]*D[-1],) if inside else ()
            states.append((D,lo,up,ps,sum(up)-k+inside,int(k==2)))
N = len(states)
def idx(i,r,h):
    return 12*i + 2*r + h

arcs = []
for i,(D,lo,up,ps,_,_) in enumerate(states):
    for j,(E,down,_,qs,rank,wide) in enumerate(states):
        v,_ = link(D,up,E,down)
        if v != INF:
            arcs.append((i,j,v+cost(qs)-S//2))

# Ensure rounding DOWN even on arbitrarily long walks is safe to use:
# detect a negative directed cycle in the integer-weight transfer graph.
pot = [0]*N
for _ in range(N):
    old = pot.copy()
    for i,j,w in arcs:
        pot[j] = min(pot[j],old[i]+w)
    if old==pot:
        break
assert all(pot[j]<=pot[i]+w for i,j,w in arcs), "negative transfer cycle"

# Exact integer shortest walks, distinguishing cycle ranks 0,1,...,4,>=5
# and whether any bag has two vertices. Each transition charges its new bag.
M = 12*N
dist = np.full((M,M),INF,dtype=np.int64)
np.fill_diagonal(dist,0)
adj = [[] for _ in range(M)]
for i,j,w in arcs:
    rank,wide = states[j][-2:]
    for r,h in product(range(6),range(2)):
        a,b = idx(i,r,h),idx(j,min(5,r+rank),h|wide)
        dist[a,b] = min(dist[a,b],w)
        adj[a].append((b,w))
for v in range(M):
    l,r = dist[:,v:v+1],dist[v:v+1,:]
    np.minimum(dist,np.where((l<INF)&(r<INF),l+r,INF),out=dist)

@cache
def tails(src,k,dt):
    out = {}
    for j,(E,_,up,_,_,_) in enumerate(states):
        if len(E)!=k or up!=(1,)*k:
            continue
        lastcost = cost(tuple(e*dt for e in E))
        for r,h in product(range(6),range(2)):
            dst = idx(j,r,h)
            z = int(dist[src,dst])
            if z<INF:
                out[r,h] = min(out.get((r,h),(INF,)),(z+lastcost,dst))
    return out

@cache
def arm(B,outgoing,k,dt):
    out = {}
    for i,(D,down,_,ps,rank,wide) in enumerate(states):
        first,_ = link(B,outgoing,D,down)
        if first==INF:
            continue
        src = idx(i,rank,wide)
        start = first+cost(ps)-S//2
        for key,(z,dst) in tails(src,k,dt).items():
            out[key] = min(out.get(key,(INF,)),(start+z,src,dst))
    return out

best = {}
for k in (1,2):
    for inside in range(k):
        for L in product(range(3),repeat=k):
            for R in product(range(3),repeat=k):
                if L>R or any(l+r==0 for l,r in zip(L,R)):
                    continue
                B = tuple(l+r+inside for l,r in zip(L,R))
                bps = (B[0]*B[-1],) if inside else ()
                br = sum(L)+sum(R)-k+inside
                for a,b in product((1,2),repeat=2):
                    dt = a+b
                    for (rl,hl),(zl,sl,tl) in arm(B,L,a,dt).items():
                        for (rr,hr),(zr,sr,tr) in arm(B,R,b,dt).items():
                            key = min(5,br+rl+rr), int(k==2)|hl|hr
                            # Minus S/2 for each of the bottom and top bags.
                            z = zl+zr+cost(bps)-S
                            rec = (z,B,bps,L,R,sl,tl,sr,tr,dt)
                            if key not in best or z<best[key][0]:
                                best[key] = rec

def tight_path(src,dst):
    prev = {src:None}
    q = deque([src])
    while q and dst not in prev:
        x = q.popleft()
        for y,w in adj[x]:
            if y not in prev and int(dist[x,dst])==w+int(dist[y,dst]):
                prev[y]=x
                q.append(y)
    assert dst in prev
    path = []
    x = dst
    while x is not None:
        path.append(x//12)
        x = prev[x]
    return path[::-1]

print("transfer states, arcs:",N,len(arcs))
print("Certified lower bounds on R-d; column 5 means cycle rank >=5.")
for h in (0,1):
    print("has nonsingleton bag:",bool(h),
          [str(Fraction(best[r,h][0],S)) if (r,h) in best else None for r in range(6)])

for key in (min((x for x in best if x[1]),key=lambda x:best[x][0]),(5,1)):
    z,B,bps,L,R,sl,tl,sr,tr,dt = best[key]
    ps = list(bps)
    paths = [tight_path(sl,tl),tight_path(sr,tr)]
    for out,path in zip((L,R),paths):
        prevD,prevup = B,out
        for i in path:
            D,down,up,inner,_,_ = states[i]
            ps.extend(link(prevD,prevup,D,down)[1])
            ps.extend(inner)
            prevD,prevup = D,up
        ps.extend(e*dt for e in prevD)
    layers = 2+sum(map(len,paths))
    n = len(B)+1+sum(len(states[i][0]) for path in paths for i in path)
    assert cost(ps)-layers*S//2==z and min(5,len(ps)-n+1)==key[0]
    print("optimized category",key,"arm lengths",[len(p)+1 for p in paths],
          "bottom degrees",B,"bottom outgoing",L,R,"top degree",dt,
          "products",sorted(Counter(ps).items()),"n,m",n,len(ps))
    print("internal bags per arm (down,up,internal edge count)",
          [[(states[i][1],states[i][2],len(states[i][3])) for i in p] for p in paths])
```
