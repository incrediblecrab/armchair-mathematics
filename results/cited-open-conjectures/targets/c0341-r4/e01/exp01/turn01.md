```python
import itertools as it
import heapq
import random
import numpy as np

def skeleton(m):
    return ([(0, 2+i) for i in range(m)] + [(1, 2+i) for i in range(m)]
            + [(2+i, 2+(i+1)%m) for i in range(m)])

# Distances in the parity lift of the weighted branch multigraph.
# Modes 0,1,2 mean both paths, even only, odd only, respectively.
def odd_girth(n, edges, s, modes, L):
    adj = [[] for _ in range(2*n)]
    for (u,v), a, mode in zip(edges, s, modes):
        for d in ([2*a, L-2*a] if mode == 0 else
                  [2*a] if mode == 1 else [L-2*a]):
            for b in (0,1):
                i, j = 2*u+b, 2*v+(b^(d&1))
                adj[i].append((j,d)); adj[j].append((i,d))
    ans = 10**9
    for v in range(n):
        src = 2*v
        ds = [10**9]*(2*n); ds[src] = 0
        pq = [(0,src)]
        while pq:
            d,u = heapq.heappop(pq)
            if d != ds[u] or d >= ans: continue
            if u == src+1:
                ans = d
                break
            for w,h in adj[u]:
                if d+h < ds[w]:
                    ds[w] = d+h
                    heapq.heappush(pq,(d+h,w))
    return ans

# Exact attainable branch distance vectors: d_uv = k - |A_u intersect A_v|.
# Palette permutations let us fix the first set and one second set per overlap.
def distances(m,k,E):
    B = k+1
    sets = [sum(1<<j for j in c) for c in it.combinations(range(2*k+1),k)]
    D = np.array([[k-(a&b).bit_count() for b in sets] for a in sets],np.int32)
    N = len(sets)
    out = np.zeros(B**len(E),np.bool_)
    axes = np.ogrid[tuple(slice(0,N) for _ in range(m))]
    for j in [next(j for j in range(N) if D[0,j]==h) for h in range(B)]:
        ix = [0,j,*axes]
        idx = np.zeros((N,)*m,np.int32)
        for u,v in E:
            idx *= B
            idx += D[ix[u],ix[v]]
        out[idx.ravel()] = True
    return out.reshape((B,)*len(E))

def covered(C,modes):
    A = C.copy()
    # Array coordinates t=s-1. Both: t <= d <= t+1.
    # Even only: d <= t+1. Odd only: d >= t.
    for e,mode in enumerate(modes):
        V = A.swapaxes(0,e)
        if mode in (0,1):
            V[:-1] |= V[1:].copy()
            if mode == 1:
                np.logical_or.accumulate(V,axis=0,out=V)
        else:
            W = V[::-1]
            np.logical_or.accumulate(W,axis=0,out=W)
    return A

def paired_admissible(m,k,E):
    # A short odd cycle with a chord splits into two odd closed walks:
    # use opposite-parity chord paths, whose lengths sum to L. One walk
    # is still short. Thus only induced skeleton cycles need checking.
    n,L,B = m+2,2*k+3,k+1
    A = np.ones((B,)*len(E),np.bool_)
    motifs = {}
    for h in range(3,n+1):
        for T in it.combinations(range(n),h):
            ix = [i for i,(u,v) in enumerate(E) if u in T and v in T]
            if len(ix)!=h: continue
            F = [E[i] for i in ix]
            if any(sum(w in e for e in F)!=2 for w in T): continue
            order = [T[0]]
            for _ in range(h-1):
                nxt = [w for w in T if w not in order and any(
                    set(e)=={order[-1],w} for e in F)]
                if not nxt: break
                order.append(nxt[0])
            if len(order)!=h: continue
            cycle = [(i,(i+1)%h) for i in range(h)]
            ei = [next(i for i in ix if set(E[i])=={order[u],order[v]})
                  for u,v in cycle]
            if h not in motifs:
                tab = np.zeros((B,)*h,np.bool_)
                for t in np.ndindex(tab.shape):
                    tab[t] = odd_girth(h,cycle,[x+1 for x in t],[0]*h,L)>=L
                motifs[h] = tab
            shape = tuple(B if i in ix else 1 for i in range(len(E)))
            A &= motifs[h].transpose(np.argsort(ei)).reshape(shape)
    return A

rng = random.Random(740021)
for m,k in [(4,1),(4,2),(4,3),(5,1),(5,2)]:
    E = skeleton(m); L = 2*k+3
    C = distances(m,k,E)
    A = paired_admissible(m,k,E)
    P = covered(C,[0]*len(E))
    bad = A & ~P
    misses = int(bad.sum())
    print("PAIRED m,k,total,admissible,with_exact_(2k+1:k),unresolved:",
          m,k,A.size,int(A.sum()),int(A.sum())-misses,misses,flush=True)
    for idx in np.flatnonzero(bad.ravel())[:3]:
        s = tuple(int(i)+1 for i in np.unravel_index(idx,bad.shape))
        print("unresolved s,odd_girth",s,odd_girth(m+2,E,s,[0]*len(E),L))
    del A,P,bad
    for mode_name,modes in [
        ("single", [1+(i%2) for i in range(len(E))]),
        ("mixed", [i%3 for i in range(len(E))])]:
        P = covered(C,modes)
        good = fail = 0
        for _ in range(1000):
            s = tuple(rng.randint(1,k+1) for _ in E)
            if odd_girth(m+2,E,s,modes,L)<L: continue
            if P[tuple(i-1 for i in s)]: good += 1
            else:
                fail += 1
                if fail==1: print("unresolved",mode_name,m,k,s)
        print(mode_name,m,k,"sample_admissible,exact_colored,unresolved",
              good+fail,good,fail,flush=True)
        del P
    del C
```
