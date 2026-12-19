```python
from collections import Counter, deque
from itertools import product
from random import Random
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

def search(m, deadline):
    # Same hosts and uniform-weight test, now with one variable per individual edge.
    n = 4*m + 2
    t = (2*n + 4)//5
    rng = Random(9200+m)
    def pair(u,v):
        return (u,v) if u<v else (v,u)
    edges = set()
    for i in range(m):
        j, r = (i+1)%m, 3*m+i
        edges.update((pair(i,r),pair(j,r)))
        for p in (1,2):
            u,v = p*m+i,p*m+j
            edges.update(pair(a,b) for a,b in
                         [(u,4*m+p-1),(u,i),(u,v),(u,r),(v,r)])
    E = sorted(edges)
    q = len(E)
    assert q == 12*m
    eid = {e:i for i,e in enumerate(E)}
    N = [[] for _ in range(n)]
    for i,(u,v) in enumerate(E):
        N[u].append((v,i))
        N[v].append((u,i))
    F = []
    def walk(s,u,used,P):
        for v,i in N[u]:
            if v==s and len(P) in (2,4) and P[0]<i:
                F.append(tuple(sorted(P+[i])))
            elif v>s and not (used>>v&1) and len(P)<4:
                walk(s,v,used|1<<v,P+[i])
    for s in range(n):
        walk(s,s,1<<s,[])
    assert len(F)==len(set(F))
    byedge = [[] for _ in E]
    for C in F:
        z = sum(1<<i for i in C)
        for i in C:
            byedge[i].append(z^(1<<i))

    def act(v,a,s,f):
        if v>=4*m:
            return 4*m+((v-4*m)^f)
        p,i = divmod(v,m)
        j = (s*i+a-int(p==3 and s==-1))%m
        return (3-p if f and p in (1,2) else p)*m+j
    perms = []
    for a,s,f in product(range(m),(1,-1),(0,1)):
        perms.append(tuple(eid[pair(act(u,a,s,f),act(v,a,s,f))] for u,v in E))

    def mis(A,target=None):
        best,bs = None, 0 if target is None else target-1
        def rec(P,S,k):
            nonlocal best,bs
            if k>bs:
                best,bs = S,k
                if target is not None:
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

    def odd_girth(A):
        g = float("inf")
        for s in range(n):
            dist = {2*s:0}
            Q = deque([2*s])
            while Q:
                x = Q.popleft()
                if x==2*s+1:
                    g = min(g,dist[x])
                    break
                L = A[x//2]
                while L:
                    b = L&-L
                    L ^= b
                    y = 2*(b.bit_length()-1)+1-(x&1)
                    if y not in dist:
                        dist[y] = dist[x]+1
                        Q.append(y)
        return g

    # Necessary by Lemma 1 with unit costs, including for disconnected subgraphs.
    emin = 7*(n-2*(t-1))
    card = CardEnc.atleast(list(range(1,q+1)),emin,top_id=q,
                           encoding=EncType.totalizer)
    seen, hist = set(), Counter()
    best, models = n, 0
    ep = [(1<<u)|(1<<v) for u,v in E]
    print("UNRESTRICTED",m,"vars",q,"cycle counts",dict(Counter(map(len,F))),
          "target alpha <=",t-1,"necessary edge count >=",emin,flush=True)
    with Minisat22(bootstrap_with=[[-i-1 for i in C] for C in F]+card.clauses) as sat:
        sat.set_phases(list(range(1,q+1)))
        nextprint = monotonic()+20
        while monotonic()<deadline:
            # Bound the time spent in any one solver call, preserving learned clauses.
            sat.conf_budget(20000)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                print("UNRESTRICTED UNSAT",m,"all admissible alpha >=",t,
                      "models",models,"IS cuts",len(seen),"alpha histogram",
                      sorted(hist.items()),flush=True)
                return
            models += 1
            base = sum(1<<(i-1) for i in sat.get_model() if 1<=i<=q)
            rest = [i for i in range(q) if not(base>>i&1)]
            rng.shuffle(rest)
            z = base
            for i in rest:
                if all(z&B!=B for B in byedge[i]):
                    z |= 1<<i
            A = [0]*n
            for i,(u,v) in enumerate(E):
                if z>>i&1:
                    A[u] |= 1<<v
                    A[v] |= 1<<u
            S = mis(A)
            k = S.bit_count()
            hist[k] += 1
            if k<best:
                best = k
                print("incumbent",m,k,"edges",z.bit_count(),"odd girth",odd_girth(A),
                      "retained mask (lexicographically sorted host edges, LSB first)",
                      hex(z),flush=True)
            if k<t:
                kept = [e for i,e in enumerate(E) if z>>i&1]
                cc = CardEnc.atleast(list(range(1,n+1)),k+1,top_id=n)
                with Minisat22(bootstrap_with=cc.clauses+[[-u-1,-v-1] for u,v in kept]) as chk:
                    assert not chk.solve()
                g = odd_girth(A)
                assert g>=7 and 2*n>5*k
                print("HIT",m,"n",n,"alpha",k,"odd girth",g,"edges",kept,
                      "maximum IS",[v for v in range(n) if S>>v&1],flush=True)
                return

            # Strengthen one positive clause; all images are valid cuts, not
            # assumptions that a potential solution is symmetric.
            missing = [i for i in rest if not(z>>i&1)]
            rng.shuffle(missing)
            missing.sort(key=lambda i: ep[i]&S==ep[i])
            for i in missing:
                u,v = E[i]
                A[u] |= 1<<v
                A[v] |= 1<<u
                if ep[i]&S==ep[i]:
                    U = mis(A,t)
                    if U is None:
                        A[u] ^= 1<<v
                        A[v] ^= 1<<u
                    else:
                        S = U
            while S.bit_count()>t:
                S &= S-1
            C = tuple(i for i,e in enumerate(ep) if S&e==e)
            assert all(not(base>>i&1) for i in C) and C not in seen
            for perm in perms:
                D = tuple(sorted(perm[i] for i in C))
                if D not in seen:
                    seen.add(D)
                    sat.add_clause([i+1 for i in D])
            if monotonic()>nextprint:
                print("progress",m,"models",models,"cuts",len(seen),"best",best,flush=True)
                nextprint = monotonic()+20
    print("UNRESTRICTED PARTIAL",m,"models",models,"cuts",len(seen),"best",best,flush=True)

start = monotonic()
search(6,start+65)
search(9,start+280)
```
