```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
from math import isqrt
from collections import Counter
import numpy as np

def presentations(h):
    for e in (1, 2, 3):
        m = h-e
        for b in range(1, m-1):
            D = m-b
            par = [-1] + list(range(D)) + [0]*(b-1)
            depth = [0] + list(range(1,D+1)) + [1]*(b-1)
            def extend(first, used):
                if len(par) == h:
                    yield b, D, tuple(par[m:]), tuple(par)
                    return
                for a in range(first, len(par)):
                    if depth[a] >= D: continue
                    if D < a < m and a > D+used+1: continue
                    par.append(a)
                    depth.append(depth[a]+1)
                    yield from extend(a, max(used,a-D) if D<a<m else used)
                    depth.pop()
                    par.pop()
            yield from extend(1,0)

def rooted_code(adj, i, p):
    return "("+"".join(sorted(rooted_code(adj,j,i) for j in adj[i] if j!=p))+")"

def canonical(par):
    h = len(par)
    adj = [[] for _ in par]
    sz = [1]*h
    for i in range(h-1,0,-1):
        a = par[i]
        adj[a].append(i); adj[i].append(a)
        sz[a] += sz[i]
    centers = [i for i in range(h)
               if 2*max([h-sz[i]]+[sz[j] for j in adj[i] if par[j]==i])<=h]
    return min(rooted_code(adj,i,-1) for i in centers)

def is_broom(par):
    deg = [1]*len(par)
    deg[0] = 0
    for a in par[1:]: deg[a] += 1
    big = [i for i,d in enumerate(deg) if d>=3]
    if not big: return True
    if len(big)>1: return False
    w, = big
    return (sum(deg[i]>1 for i in range(1,len(par)) if par[i]==w)
            + int(w!=0 and deg[par[w]]>1)) <= 1

def above_radius(par,x,T2):
    # Positive lower bounds for every LDL pivot certify x/T > rho.
    down = [x]*len(par)
    for i in range(len(par)-1,0,-1):
        d = down[i]
        if d<=0: return False
        down[par[i]] -= (T2+d-1)//d
    return down[0]>0

def possible_attachments(par,x,T2):
    # All directed pivots at x/T > rho are positive. Round pivots UP,
    # including in the rerooting pass. The true pivot at a divided by T
    # is P_H(x/T)/P_{H-a}(x/T). Thus x*pivot < 2*T^2 proves a loss.
    h = len(par)
    down = [x]*h
    term = [0]*h
    for i in range(h-1,0,-1):
        assert down[i]>0
        term[i] = T2//down[i]
        down[par[i]] -= term[i]
    full = down.copy()
    for i in range(1,h):
        up = full[par[i]]+term[i]
        assert up>0
        full[i] -= T2//up
    return tuple(i for i in range(h) if x*full[i]>=2*T2)

for h in range(15,26):
    B = max((k-1)**(2*h-2*k-1) for k in range(3,h))
    T = 1 << (B.bit_length()+80)
    T2 = T*T
    gu = {c:1+isqrt(c*c*T2//B) for c in (1,3)}
    ix = np.arange(1,h)
    counts = Counter()
    seen = set()
    near = {}
    for b,D,extra,par in presentations(h):
        if is_broom(par): continue
        counts["presentations"] += 1
        key = canonical(par)
        if key in seen: continue
        seen.add(key)
        A = np.zeros((h,h))
        A[ix,par[1:]] = A[par[1:],ix] = 1
        guess = int(float(np.linalg.eigvalsh(A)[-1])*T)
        step = max(1,gu[1]//4096)
        hi = guess + step
        while not above_radius(par,hi,T2):
            step *= 2
            hi = guess+step
        cand = possible_attachments(par,hi+gu[3],T2)
        if cand:
            near[key] = (b,D,extra,cand)
            weak = possible_attachments(par,hi+gu[1],T2)
            if weak:
                print("UNRESOLVED AT 1",h,b,D,extra,weak,flush=True)
                counts["at1"] += 1
    print("h",h,"presentations",counts["presentations"],"unique non-brooms",len(seen),
          "unresolved at 1,3",counts["at1"],len(near),
          "at 3 (b,D,extra parents,attachments)",list(near.values())[:40],flush=True)
```
