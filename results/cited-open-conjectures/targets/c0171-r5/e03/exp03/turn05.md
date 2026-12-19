```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import isqrt
import numpy as np
from pysat.solvers import Solver

Q = 10**12
@lru_cache(None)
def unit(p):
    return isqrt(Q*Q//p)

def bfs(adj,s):
    d = [-1]*len(adj)
    d[s] = 0
    q = [s]
    for u in q:
        for v in adj[u]:
            if d[v]<0:
                d[v] = d[u]+1
                q.append(v)
    return d

def instance(kind,L,stretch):
    E = []
    n = L
    def path(u,v,t):
        nonlocal n
        for _ in range(t-1):
            E.append((u,n))
            u,n = n,n+1
        E.append((u,v))
    if kind=="chords":
        for i in range(L):
            path(i,(i+1)%L,stretch if i%7 in (2,3) else 1)
        for i in range(L):
            for j in (2,3,4):
                if (i%6,j) in ((0,2),(0,3),(0,4),(1,3),(2,2),(4,2),(4,3)):
                    path(i,(i+j)%L, 2 if (i+j)%7==0 else 1)
    else:
        for i in range(L):
            for k in range(1+(i%4==0)+(i%7==3)):
                x,n = n,n+1
                for j in range(2+(i%3!=1 and k==0)):
                    path(x,(i+j)%L,stretch if j==0 and i%5==1 else 1)
    assert len(set(tuple(sorted(e)) for e in E))==len(E)
    return n,E

def experiment(kind,L,stretch):
    n,E = instance(kind,L,stretch)
    G = [[] for _ in range(n)]
    for i,(u,v) in enumerate(E):
        G[u].append((v,i))
        G[v].append((u,i))
    adj = [[v for v,i in row] for row in G]
    D = np.array([bfs(adj,u) for u in range(n)],dtype=np.int16)
    assert D.min()==0
    def gauge(root,labels):
        p = [None]*n
        p[root] = 0
        q,tree = [root],set()
        for u in q:
            for v,i in G[u]:
                if p[v] is None:
                    p[v] = p[u]^labels[i]
                    q.append(v)
                    tree.add(i)
        return tree,p

    T,_ = gauge(0,[0]*len(E))
    chords = sorted(set(range(len(E)))-T)
    b = len(chords)
    labels = [0]*len(E)
    for k,i in enumerate(chords):
        labels[i] = 1<<k

    # For a source v, normalize its BFS tree to be uncrossed. An odd
    # cotree edge xy gives paths of BOTH signs to w within
    # D[v,x]+1+D[y,w]: use either the prefix through xy or the tree
    # prefix to y, followed by the same shortest y-w suffix.
    # Conversely a path opposite to the tree sign must use an odd edge.
    # Thus the farther sheet distance is the minimum over odd edges
    # of the following two-orientation bound, with no relaxation.
    profiles = []
    for v in range(n):
        tree,p = gauge(v,labels)
        forms,ell = [],[]
        for i,(x,y) in enumerate(E):
            if i not in tree:
                forms.append(labels[i]^p[x]^p[y])
                ell.append(1+np.minimum(D[v,x]+D[y],D[v,y]+D[x]))
        assert len(set(forms))==b and 0 not in forms
        profiles.append((forms,np.stack(ell)))

    def verify(bits):
        adj2 = [[] for _ in range(2*n)]
        for i,(x,y) in enumerate(E):
            odd = int(bool(labels[i]&bits))
            for s in (0,1):
                u,v = 2*x+s,2*y+(s^odd)
                adj2[u].append(v)
                adj2[v].append(u)
        ecc = []
        for v in range(n):
            dist = bfs(adj2,2*v)
            assert min(dist)==0
            ecc.append(max(dist))
            forms,ell = profiles[v]
            active = [k for k,g in enumerate(forms) if (g&bits).bit_count()%2]
            assert ecc[-1]==int(ell[active].min(axis=0).max())
        return min(ecc)

    def exists(t):
        # radius >= t iff each source has a target for which ALL its
        # short-edge witnesses are even. Encode this exactly in SAT.
        clauses = [list(range(1,b+1))]
        top = b
        def var():
            nonlocal top
            top += 1
            return top
        table = {1<<k:k+1 for k in range(b)}
        def parity(g):
            if g not in table:
                bit = g&-g
                x,y = table[bit],parity(g^bit)
                z = table[g] = var()
                clauses.extend(([-x,-y,-z],[x,y,-z],[x,-y,z],[-x,y,z]))
            return table[g]
        for v,(forms,ell) in enumerate(profiles):
            if int(D[v].max())>=t:
                continue
            opts = set()
            for row in (ell<t).T:
                ids = row.nonzero()[0]
                if len(ids)<b:
                    opts.add(frozenset(forms[k] for k in ids))
            if not opts:
                return False,None
            if frozenset() in opts:
                continue
            mini = []
            for opt in sorted(opts,key=len):
                if not any(prev<=opt for prev in mini):
                    mini.append(opt)
            if len(mini)==1:
                clauses.extend([-parity(g)] for g in mini[0])
            else:
                selectors = []
                for opt in mini:
                    s = var()
                    selectors.append(s)
                    clauses.extend([-s,-parity(g)] for g in opt)
                clauses.append(selectors)
        with Solver(name='g3',bootstrap_with=clauses) as sol:
            sol.conf_budget(30000)
            res = sol.solve_limited()
            if res:
                bits = sum(1<<(i-1) for i in sol.get_model() if 1<=i<=b)
                r = verify(bits)
                assert r>=t and bits
                return True,(r,bits)
            return res,None

    lo = verify(1)
    bits = 1
    hi = min(n,min(int(ell.max()) for _,ell in profiles))
    while lo<hi:
        t = (lo+hi+1)//2
        ok,w = exists(t)
        if ok is None:
            break
        if ok:
            lo,bits = w
        else:
            hi = t-1

    # All placements of 0, 1, or 2 rungs. Unbalanced signings can only
    # shorten distances on adding rungs. For a balanced signing with a
    # rung at s, the two copies are joined there: radius <= ecc_base(s)+1.
    d = [len(row) for row in G]
    H = Counter(d[x]*d[y] for x,y in E)
    bare = 2*sum(c*unit(p) for p,c in H.items())
    weakest = None
    for j in range(3):
        for S in combinations(range(n),j):
            ds = d.copy()
            touched = set()
            for s in S:
                ds[s] += 1
                touched.update(i for _,i in G[s])
            Rlo = bare + sum(Q//ds[s] for s in S)
            for i in touched:
                x,y = E[i]
                Rlo += 2*(unit(ds[x]*ds[y])-unit(d[x]*d[y]))
            cap = max(hi,1+min(int(D[s].max()) for s in S)) if S else hi
            candidate = (Rlo-(cap+1)*Q,S,cap)
            if weakest is None or candidate<weakest:
                weakest = candidate
    return n,b,(lo,hi),hex(bits),sorted(H.items()),weakest

print("Nonzero signings: exact worst bare radius if endpoints coincide; BFS-checked attaining bits.")
print("Last tuple: certified lower gap even with a nonempty private-leaf layer,"
      " worst rung set of size <=2, bare radius cap. Q =",Q)
for kind in ("chords","pages"):
    for L in (12,17,23,29):
        for stretch in (1,5):
            print(kind,L,stretch,experiment(kind,L,stretch),flush=True)
```
