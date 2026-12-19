```python
from functools import cache
from collections import Counter
from itertools import combinations
from math import comb, gcd
import numpy as np

@cache
def parts(n, m):
    if n == 0:
        return ((),)
    return tuple((b,) + w for b in range(1, min(n, m) + 1)
                 for w in parts(n - b, b))

def raw_count(p):
    total = 0
    for m in range(3, (p - 1) // 3 + 1):
        N, Q = p - m, (p - 1) // m
        types = [1] + [0] * N
        for b in range(1, m + 1):
            for a in range(b, N + 1):
                types[a] += types[a - b]
        dp = {(0, 0): 1}
        for a in range(1, N + 1):
            nxt = dp.copy()
            for (n, q), v in dp.items():
                for j in range(1, min((N - n) // a, Q - q) + 1):
                    key = (n + j*a, q + j)
                    nxt[key] = nxt.get(key, 0) + v * comb(types[a] + j - 1, j)
            dp = nxt
        total += sum(dp.get((N, q), 0) for q in range(3, Q + 1))
    return total

def search(p, m, q, additive, stats, examples):
    N, P = p - m, p - 1  # budget after reserving the axis direction
    # Phi[k] = 2*sum(B) + sum_over_off_axis_fibers(2*min(w,k)-1).
    # If two distinct rays reach weight k, the outside-slope bounds from
    # S_1,...,S_k imply Phi[k] <= 2P + (2k-1)(2q-4).
    limits = [P] + [2*P + (2*k-1)*(2*q-4) for k in range(1, m+1)]
    ray = []
    for a in range(1, N-q+2):
        half = (m+a+2)//2
        if 1+m+a+half > p:
            break
        for w in parts(a, m):
            s, b = len(w), w[0]
            if b == 1:
                charge = int(s > gcd(p-1, m-1))
            else:
                charge = int(s > 1 and not (b == m and w[1:] == (1,)))
            B = max(m+b-1+charge, half, m+a-s if additive else 0)
            if B > P-m-a or B+(q-1)*m > P:
                continue
            if 2*B+s+(q-1)*(2*m+1) > limits[1]:
                continue
            ray.append((b, a, w, B))
    ray.sort()
    if not ray:
        return
    K, H = len(ray), ray[-1][0]
    stride = 2*m
    ones = [((1 << (stride*d))-1)//((1 << stride)-1) for d in range(N+1)]
    rect = [[v*((1 << c)-1) for v in ones] for c in range(2*m)]
    above = [0] + [ones[N]*(((1 << stride)-1) ^ ((1 << (2*k-1))-1))
                   for k in range(1,H+1)]
    costs, exterior, cnt = [], [], []
    for b,a,w,B in ray:
        costs.append((B,) + tuple(2*B + sum(2*min(z,k)-1 for z in w)
                                  for k in range(1,H+1)))
        cnt.append(tuple(sum(z >= t for z in w) for t in range(1,H+1)))
        exterior.append((0,) + tuple(
            sum(((1 << (e+z-1))-1) << (j*stride)
                for j,z in enumerate(w[q-2:])) for e in range(1,H+1)))
    A = np.array([v[1] for v in ray], dtype=np.int16)
    C = np.array(costs, dtype=np.int16)
    # Independent minima for each additive metric: exactly r rays, mass n,
    # chosen with repetition from the first i ray types.
    dp = np.full((K+1,q+1,N+1,H+1), 4096, dtype=np.int16)
    dp[0,0,0,:] = 0
    for i,(_,a,_,_) in enumerate(ray):
        D = dp[i+1]
        D[:] = dp[i]
        for r in range(1,q+1):
            np.minimum(D[r,a:], D[r-1,:N+1-a]+C[i], out=D[r,a:])
    if dp[K,q,N,0] > P or dp[K,q,N,1] > limits[1]:
        return

    @cache
    def choices(r,n):
        I = np.flatnonzero(A <= n-r+1)
        V = dp[I+1,r-1,n-A[I]] + C[I]
        ok = ((V[:,0]+(q-r)*m <= P) &
              (V[:,1]+(q-r)*(2*m+1) <= limits[1]))
        return tuple(zip(I[ok].tolist(), V[ok].tolist()))

    pick = []
    def visit(r,n,last,spent,mask,h,g):
        if r == 0:
            assert n == 0 and len(pick) == q
            for t in range(1,g+1):
                nt = sum(cnt[i][t-1] for i in pick)
                d = max(0,(nt+5)//2-q)
                mask |= rect[2*t-1][d]
            free = P - spent[0] - mask.bit_count()
            if free < 0:
                return
            stats["profiles"] += 1
            stats[("profiles",m,q)] += 1
            caps = []
            def assign(j,left):
                if j == q:
                    stats["ordered caps"] += 1
                    if any(pick[z] == pick[z-1] and caps[z] < caps[z-1]
                           for z in range(1,q)):
                        return
                    stats["unordered caps"] += 1
                    stats[("unused",left)] += 1
                    bad = any(c < m+ray[i][1]-len(ray[i][2])
                              for i,c in zip(pick,caps))
                    stats["caps violating additive"] += int(bad)
                    if not bad and len(examples) < 6:
                        examples.append((m,tuple((ray[i][2],c)
                                                 for i,c in zip(pick,caps)),
                                         mask.bit_count(),left))
                    return
                _,a,_,B = ray[pick[j]]
                for extra in range(min(left,P-m-a-B)+1):
                    caps.append(B+extra)
                    assign(j+1,left-extra)
                    caps.pop()
            assign(0,free)
            return
        for i,v in choices(r,n):
            if i > last:
                break
            b,a,_,_ = ray[i]
            if not pick:
                nh, ng, nm = b, 1, exterior[i][1]
            elif len(pick) == 1:
                nh, ng = h,b
                nm = mask | exterior[pick[0]][b] | exterior[i][h]
            else:
                nh, ng, nm = h,g,mask | exterior[i][h]
            if spent[0]+v[0]+nm.bit_count() > P:
                continue
            if any(spent[k]+v[k]+2*(nm & above[k]).bit_count() > limits[k]
                   for k in range(1,ng+1)):
                continue
            pick.append(i)
            visit(r-1,n-a,i,tuple(x+y for x,y in zip(spent,costs[i])),nm,nh,ng)
            pick.pop()
    visit(q,N,K-1,(0,)*(H+1),0,0,1)
    choices.cache_clear()

for p in (37,41):
    grid = [(t,h) for t in range(3) for h in range(3)]
    slopes = sorted({(y-h)*pow(x-t,-1,p)%p
                     for (t,h),(x,y) in combinations(grid,2) if x != t})
    print("p",p,"3x3 finite slopes",slopes,"raw profiles",raw_count(p),flush=True)
    for additive in ((False,True) if p == 37 else (True,)):
        stats, examples = Counter(), []
        for m in range(3,(p-1)//3+1):
            for q in range(3,(p-1)//m+1):
                search(p,m,q,additive,stats,examples)
        print("p",p,"additive",additive,
              {k:stats[k] for k in ("profiles","ordered caps","unordered caps",
                                    "caps violating additive")},
              "by (m,q)",{k[1:]:v for k,v in stats.items()
                           if isinstance(k,tuple) and k[0]=="profiles"},
              "unused",{k[1]:v for k,v in stats.items()
                        if isinstance(k,tuple) and k[0]=="unused"},
              "first survivors (not point sets)",examples,flush=True)
```
