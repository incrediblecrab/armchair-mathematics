```python
from collections import Counter, deque
from itertools import product
from random import Random
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import CardEnc

def pair(u,v):
    return min(u,v), max(u,v)

def optimize(m, budget):
    start = monotonic()
    rng = Random(71+m)
    n = 4*m+2
    E = set()
    for i in range(m):
        j = (i+1)%m
        r = 3*m+i
        E.update([pair(i,r),pair(j,r)])
        for p in (1,2):
            u,v = p*m+i,p*m+j
            E.update(pair(a,b) for a,b in
                     [(u,4*m+p-1),(u,i),(u,v),(u,r),(v,r)])
    def act(v,a,s,f):
        if v >= 4*m:
            return 4*m+((v-4*m)^f)
        p,i = divmod(v,m)
        j = (s*i+a-int(p==3 and s==-1))%m
        return (3-p if f and p in (1,2) else p)*m+j
    O, idx = [], {}
    for u,v in sorted(E):
        if (u,v) not in idx:
            o = sorted({pair(act(u,j*m//3,1,0),act(v,j*m//3,1,0))
                        for j in range(3)})
            assert len(o)==3 and set(o)<=E
            O.append(o)
            for e in o:
                idx[e] = len(O)-1
    q = len(O)
    assert q==4*m and len(E)==3*q
    perm = set()
    for a,s,f in product(range(m//3),[1,-1],[0,1]):
        perm.add(tuple(idx[pair(act(u,a,s,f),act(v,a,s,f))]
                       for [(u,v),*rest] in O))

    A0 = [set() for _ in range(n)]
    for u,v in E:
        A0[u].add(v)
        A0[v].add(u)
    F = set()
    def dfs(P):
        if len(P) in (3,5) and P[0] in A0[P[-1]] and P[1]<P[-1]:
            F.add(tuple(sorted({idx[pair(u,v)] for u,v in zip(P,P[1:]+P[:1])})))
        if len(P)<5:
            for v in A0[P[-1]]:
                if v>P[0] and v not in P:
                    dfs(P+[v])
    for s in range(n):
        dfs([s])
    byedge = [[] for _ in O]
    for C in F:
        for i in C:
            byedge[i].append(sum(1<<j for j in C if j!=i))

    def insert(A,h):
        B = A.copy()
        for u,v in O[h]:
            B[u] |= 1<<v
            B[v] |= 1<<u
        return B
    def mis(A,t=None):
        best,bs = None, 0 if t is None else t-1
        def rec(P,S,k):
            nonlocal best,bs
            if k>bs:
                best,bs = S,k
                if t is not None:
                    return True
            if k+P.bit_count()<=bs:
                return False
            order = []
            L,c = P,0
            while L:
                c += 1
                V = L
                while V:
                    b = V&-V
                    i = b.bit_length()-1
                    L ^= b
                    V &= L&A[i]
                    order.append((b,i,c))
            for b,i,c in reversed(order):
                if k+c<=bs:
                    break
                P ^= b
                if rec(P&~A[i], S|b, k+1):
                    return True
            return False
        rec((1<<n)-1,0,0)
        return best
    def girth(A):
        odd = float('inf')
        for s in range(n):
            dist = {2*s:0}
            que = deque([2*s])
            while que:
                x = que.popleft()
                if x==2*s+1:
                    odd = min(odd,dist[x])
                    break
                L = A[x//2]
                while L:
                    b = L&-L
                    L ^= b
                    y = 2*(b.bit_length()-1)+1-(x&1)
                    if y not in dist:
                        dist[y] = 1+dist[x]
                        que.append(y)
        return odd

    # No edge-count restriction or planar theorem: use only cycle and IS clauses.
    seen, hist = set(), Counter()
    best = n+1
    with Minisat22(bootstrap_with=[[-i-1 for i in C] for C in sorted(F)]) as sat:
        while monotonic()-start<budget:
            if not sat.solve():
                print("EXACT MINIMUM",m,best,"SAT models",sum(hist.values()),
                      "alpha histogram of saturated extensions",sorted(hist.items()),
                      "IS clauses",len(seen),"cycle clauses",len(F),flush=True)
                return
            mask = sum(1<<(i-1) for i in sat.get_model() if 1<=i<=q)
            rest = [i for i in range(q) if not(mask>>i&1)]
            rng.shuffle(rest)
            # A legal supergraph supplies an independent set valid for the model.
            for i in rest:
                if all(mask&x!=x for x in byedge[i]):
                    mask |= 1<<i
            A = [0]*n
            for i in range(q):
                if mask>>i&1:
                    A = insert(A,i)
            S = mis(A)
            k = S.bit_count()
            hist[k] += 1
            if k<best:
                best = k
                kept = [e for i,o in enumerate(O) if mask>>i&1 for e in o]
                at = CardEnc.atleast(list(range(1,n+1)),k+1,top_id=n)
                with Minisat22(bootstrap_with=at.clauses+
                               [[-u-1,-v-1] for u,v in kept]) as cert:
                    assert not cert.solve()
                g = girth(A)
                assert g>=7
                print("INCUMBENT",m,"alpha",k,"odd girth",g,
                      "orbit representatives",[o[0] for i,o in enumerate(O) if mask>>i&1],
                      "maximum IS",[v for v in range(n) if S>>v&1],flush=True)

            def hits(i,U):
                return any((U>>u&1) and (U>>v&1) for u,v in O[i])
            missing = [i for i in rest if not(mask>>i&1)]
            rng.shuffle(missing)
            missing.sort(key=lambda i:hits(i,S))
            for i in missing:
                B = insert(A,i)
                if not hits(i,S):
                    A = B
                else:
                    U = mis(B,best)
                    if U is not None:
                        A,S = B,U
            while S.bit_count()>best:
                S &= S-1
            C = tuple(i for i in range(q) if hits(i,S))
            assert C not in seen and all(not(mask>>i&1) for i in C)
            for p in sorted(perm):
                D = tuple(sorted(p[i] for i in C))
                if D not in seen:
                    seen.add(D)
                    sat.add_clause([i+1 for i in D])
    print("INCOMPLETE",m,"best realized alpha",best,"models",sum(hist.values()),
          "IS clauses",len(seen),flush=True)

optimize(6,45)
optimize(9,230)
```
