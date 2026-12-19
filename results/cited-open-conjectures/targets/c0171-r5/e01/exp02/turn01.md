```python
from collections import Counter, deque
from functools import cache
from itertools import combinations
from math import isqrt
import networkx as nx

Q = 10**18

@cache
def weight(a, b):
    k = a*b
    lo = isqrt(Q*Q//k)
    return lo, lo + (lo*lo*k != Q*Q)

def evaluate(A, chords):
    L = 2*A + A%2
    adj = [[] for _ in range(A+1)]
    for u, v in chords:
        adj[u].append(v)
        adj[v].append(u)
    d = [2+len(t) for t in adj]
    for v in range(A):
        adj[v].append(v+1)
        adj[v+1].append(v)
    dist = [-1]*(A+1)
    dist[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        if u == A:
            break
        for v in adj[u]:
            if dist[v] < 0:
                dist[v] = dist[u]+1
                q.append(v)
    s = dist[A]
    rad = (L+s)//2
    counts = Counter({(2, 2): L-2})
    counts[2, d[0]] += 1
    counts[2, d[A]] += 1
    for u in range(A+1):
        for v in adj[u]:
            if u < v:
                a, b = d[u], d[v]
                counts[(a,b) if a <= b else (b,a)] += 1
    lo = hi = -rad*Q
    for (a,b), c in counts.items():
        x,y = weight(a,b)
        lo += c*x
        hi += c*y
    return lo, hi, s, rad, counts

def mask_edges(mask, edges):
    while mask:
        bit = mask & -mask
        yield edges[bit.bit_length()-1]
        mask ^= bit

def exhaustive(A, two_hubs):
    edges = [(u,v) for u in range(A+1) for v in range(u+2,A+1)]
    if not two_hubs:
        masks = range(1, 1 << len(edges))
    else:
        masks = set()
        for i,j in combinations(range(A+1),2):
            allowed = sum(1 << k for k,e in enumerate(edges) if i in e or j in e)
            sub = allowed
            while sub:
                masks.add(sub)
                sub = (sub-1) & allowed
    for m in masks:
        ch = list(mask_edges(m,edges))
        yield A, ch, ch

def scaled():
    for A in (12,24,48,96,192,384,768):
        for h in (1,2,4,8,16,32):
            if 2*h > A:
                continue
            for layout in ("left","middle","spread"):
                start = (A-h)//2
                hubs = (list(range(h)) if layout == "left" else
                        list(range(start,start+h)) if layout == "middle" else
                        [(2*i+1)*(A+1)//(2*h) for i in range(h)])
                for step in (1,2,3):
                    for stagger in (False,True):
                        ch = set()
                        for i,u in enumerate(hubs):
                            for v in range(i%step if stagger else 0,A+1,step):
                                if abs(u-v) > 1:
                                    ch.add((min(u,v),max(u,v)))
                        if ch:
                            yield A, sorted(ch), (h,layout,step,stagger)

def verify(A,ch,rad):
    L = 2*A+A%2
    G = nx.cycle_graph(A+L)
    G.add_edges_from(ch)
    ecc = Counter(nx.eccentricity(G).values())
    assert min(ecc) == rad
    return dict(sorted(ecc.items()))

def run(name, graphs):
    best = most = None
    n = 0
    for A,ch,label in graphs:
        lo,hi,s,r,c = evaluate(A,ch)
        n += 1
        loss = (A-s+1)//2
        assert loss > 0
        if lo <= 0:
            print("SIGN CHECK",name,A,label,s,r,sorted(c.items()),lo,hi,
                  "eccentricities",verify(A,ch,r),flush=True)
            if hi < 0:
                return True
            import sympy as sp
            gap = sum(v/sp.sqrt(a*b) for (a,b),v in c.items())-r
            print("exact gap",gap,"sign",sp.sign(gap),flush=True)
            if gap.is_negative:
                return True
        if best is None or lo < best[0]:
            best = (lo,hi,A,ch,label,s,r,c)
        # Maximize the certified lower bound on Delta/loss.
        num = loss*Q-hi
        if most is None or num*most[1] > most[0]*loss:
            most = (num,loss,A,label,s,r,c)
    lo,hi,A,ch,label,s,r,c = best
    print(name,"tested",n,"least lower bound on R-rad",f"{lo}/{Q}",
          "witness upper bound",f"{hi}/{Q}","A,label,s,rad",A,label,s,r,
          "degree pairs",sorted(c.items()),"eccentricities",verify(A,ch,r))
    num,loss,A,label,s,r,c = most
    print("largest certified Delta/loss lower bound",f"{num}/{loss*Q}",
          "A,label,s,rad",A,label,s,r,"degree pairs",sorted(c.items()),flush=True)
    return False

for name,graphs in [
    ("all nonempty chord sets on A=6",exhaustive(6,False)),
    ("all nonempty chord sets covered by at most two hubs on A=8",exhaustive(8,True)),
    ("scaled overlapping and staggered fans on one arc",scaled()),
]:
    if run(name,graphs):
        break
```
