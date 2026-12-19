```python
from itertools import permutations
from collections import deque, Counter
from math import lcm

def swap(r, k):
    return r[:k] + (r[k+1], r[k]) + r[k+2:]

def rr(a, b):
    used = own = 0
    for t in range(len(a)):
        r = b if t % 2 else a
        g = next(g for g in r if not used & (1 << g))
        used |= 1 << g
        if not t % 2:
            own |= 1 << g
    return own

def tr(x, k):
    return k+1 if x == k else k if x == k+1 else x

def test(m):
    I = tuple(range(m))
    P = list(permutations(I))
    idx = {p:i for i,p in enumerate(P)}
    A = [rr(I,p) for p in P]
    E = [[] for _ in P]
    for i,p in enumerate(P):
        for k in range(m-1):
            j = idx[tuple(tr(y,k) for y in p)]
            mask = A[j]
            if ((mask >> k) ^ (mask >> (k+1))) & 1:
                mask ^= 3 << k
            if mask != A[i]:
                E[i].append((j,1,k))
            j = idx[swap(p,k)]
            if A[j] != A[i]:
                E[i].append((j,2,k))

    def edges(u):
        i,x = divmod(u,m)
        old = (A[i] >> x) & 1
        for j,h,k in E[i]:
            y = tr(x,k) if h == 1 else x
            w = ((A[j] >> y) & 1) - old if h == 1 else 0
            yield j*m+y,h,k,w

    def recover(u,v,h,k,parent):
        left, right = [], []
        a,b = u,v
        ancestors = {a:0}
        while parent[a] is not None:
            a,ah,ak = parent[a]
            left.append((ah,ak))
            ancestors[a] = len(left)
        while b not in ancestors:
            b,bh,bk = parent[b]
            right.append((bh,bk))
        return b, list(reversed(left[:ancestors[b]])) + [(h,k)] + right

    n = len(P)*m
    seen = bytearray(n)
    comps, bad = [], []
    conflicts = 0
    best = None
    for root in range(n):
        if seen[root]:
            continue
        seen[root] = 1
        val = {root:0}
        parent = {root:None}
        q = deque([root])
        count = 0
        while q:
            u = q.popleft()
            for v,h,k,w in edges(u):
                if v not in val:
                    assert not seen[v]
                    seen[v] = 1
                    val[v] = val[u]+w
                    parent[v] = (u,h,k)
                    q.append(v)
                elif val[v] != val[u]+w:
                    count += 1
                    start, moves = recover(u,v,h,k,parent)
                    if best is None or len(moves) < len(best[1]):
                        best = start,moves
        comps.append(len(val))
        assert not count % 2
        conflicts += count//2
        if count:
            bad.append(list(val))
    ne = sum(map(len,E))*m//2
    print("m,vertices,undirected_edges,components,cycle_rank,max_component,"
          "inconsistent_components,discrepant_fundamental_edges:",
          m,n,ne,len(comps),ne-n+len(comps),max(comps),len(bad),conflicts, flush=True)
    if not bad:
        return False

    # A shortest nonzero walk has a root on it. From that root at least
    # one inconsistent edge has BFS depth sum plus one at most its length.
    budget = 5_000_000
    exact_shortest = True
    for root in (r for component in bad for r in component):
        val = {root:0}
        dep = {root:0}
        par = {root:None}
        q = deque([root])
        while q:
            u = q.popleft()
            if 2*dep[u] >= len(best[1]):
                continue
            for v,h,k,w in edges(u):
                budget -= 1
                if v not in val:
                    dep[v] = dep[u]+1
                    val[v] = val[u]+w
                    par[v] = (u,h,k)
                    q.append(v)
                elif val[v] != val[u]+w and dep[u]+dep[v]+1 < len(best[1]):
                    best = recover(u,v,h,k,par)
        if budget < 0:
            exact_shortest = False
            break

    root,moves = best
    i,x = divmod(root,m)
    a,b = I,P[i]
    rows = []
    def lap(a,b):
        for h,k in moves:
            old = rr(a,b)
            if h == 1:
                a = swap(a,k)
            else:
                b = swap(b,k)
            new = rr(a,b)
            assert old != new
            D = tuple((((new>>j)&1)-((old>>j)&1))*(1 if h==1 else -1)
                      for j in I)
            rows.append((h,k+1,old,new,D))
        return a,b
    a,b = lap(a,b)
    assert a[x] == x and b == tuple(a[g] for g in P[i])
    end_perm = a
    order = 1
    for z in I:
        y,d = a[z],1
        while y != z:
            y,d = a[y],d+1
        order = lcm(order,d)
    for _ in range(order-1):
        a,b = lap(a,b)
    assert (a,b) == (I,P[i])
    circ = tuple(sum(D[j] for h,k,old,new,D in rows if h==1) for j in I)
    assert circ[x] and all(circ[j] == sum(D[j] for h,k,o,n,D in rows if h==2)
                          for j in I)
    print("shortest_proved,length,first_report,second_report,x:",
          exact_shortest,len(moves),I,P[i],x)
    print("one_lap_(agent,one_based_cut):", [(h,k+1) for h,k in moves])
    print("endpoint_relabeling,order,full_circulation:",end_perm,order,circ)
    print("full_lift_(agent,cut,A1_before_mask,A1_after_mask,mover_gain_coefficients):")
    for t,row in enumerate(rows,1):
        print(t,row)
    for h in (1,2):
        opposites = [(i+1,j+1) for i,r in enumerate(rows) if r[0]==h
                     for j,s in enumerate(rows) if j>i and s[0]==h and
                     all(a==-b for a,b in zip(r[-1],s[-1]))]
        print("agent,contradictory_strict_step_pairs:",h,opposites)
    return True

for m in range(5,9):
    if test(m):
        break
```
