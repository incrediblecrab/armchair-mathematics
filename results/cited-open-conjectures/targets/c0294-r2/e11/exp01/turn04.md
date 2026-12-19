```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Self-contained: no files from earlier runs are needed. Turn 1 ruled out
# Hall obstructions, so a cycle factor exists. Choose one minimizing the
# number of cycles, then maximizing its decreasing tuple of cycle lengths.
V = range(15)
cases = ((1,1,0), (0,1,5), (0,2,2))

def partitions(n, lower=3):
    if n == 0:
        yield ()
    for i in range(lower, n+1):
        for p in partitions(n-i, i):
            yield (i,)+p

# First cycle contains the distinguished vertex; the others are unordered.
shapes = [(h,)+p for h in range(3,13) for p in partitions(15-h) if p]
assert len(shapes) == 34

def lengths(f):
    unseen = (1<<15)-1
    ls = []
    while unseen:
        u = (unseen & -unseen).bit_length()-1
        n = 0
        while unseen >> u & 1:
            unseen ^= 1<<u
            n += 1
            u = f[u]
        ls.append(n)
    return tuple(sorted(ls, reverse=True))

def exchanges(shape):
    s = []
    for h in shape:
        i = len(s)
        s += list(range(i+1,i+h))+[i]
    orig = lengths(s)
    forbidden = []
    for k in (2,3,4):
        der = [p for p in permutations(range(k)) if all(i!=j for i,j in enumerate(p))]
        for ix in combinations(V,k):
            for p in der:
                es = tuple((u,s[ix[j]]) for u,j in zip(ix,p))
                if any(u==v for u,v in es):
                    continue
                f = s.copy()
                for u,v in es:
                    f[u] = v
                ls = lengths(f)
                if min(ls)>=3 and (len(ls)<len(orig) or (len(ls)==len(orig) and ls>orig)):
                    forbidden.append(es)
    return s, forbidden

class Formula:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def card(self, xs, bound, equal=False):
        fn = CardEnc.equals if equal else CardEnc.atmost
        enc = fn(lits=list(xs), bound=bound, top_id=self.n, encoding=EncType.seqcounter)
        self.n = max(self.n, enc.nv)
        self.cl.extend(enc.clauses)
    def unary(self, xs):
        if len(xs)==1:
            return xs
        n = len(xs)//2
        a,b = self.unary(xs[:n]),self.unary(xs[n:])
        y = [self.var() for _ in xs]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j:
                    self.cl.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[y[i+j-1]])
                if i+j<len(y):
                    self.cl.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-y[i+j]])
        return y

def instance(case,s,forbidden):
    z = Formula()
    a, same = {}, {}
    for u,v in combinations(V,2):
        x,y,t = z.var(),z.var(),z.var()
        a[u,v],a[v,u],same[u,v],same[v,u] = x,y,t,t
        z.cl.extend(([x,y,t],[-x,-y],[-x,-t],[-y,-t]))
    for u in V:
        z.card([same[u,v] for v in V if u!=v],2,True)
    for u,v,w in combinations(V,3):
        x,y,t = same[u,v],same[v,w],same[w,u]
        z.cl.extend(([-x,-y,t],[-y,-t,x],[-t,-x,y]))
    z.cl.extend([a[u,s[u]]] for u in V)
    z.cl.extend([-a[e] for e in es] for es in forbidden)
    deg = [z.unary([a[u,v] for v in V if u!=v]) for u in V]
    def lo(u,k,*guards):
        z.cl.append(list(guards)+[deg[u][k-1]])
    def hi(u,k,*guards):
        z.cl.append(list(guards)+[-deg[u][k]])
    if case==(1,1,0):
        # No cut assumption. Normalize the m=2 vertex by reversal.
        lo(0,10)
        hi(0,10)
        rare = []
        for u in range(1,15):
            e = z.var()
            rare.append(e)
            lo(u,3)
            hi(u,9)
            lo(u,5,e)
            hi(u,7,e)
        z.card(rare,1)
    else:
        # A 3-strong orientation is already Hamiltonian by Yeo's
        # connectivity theorem (largest part 3). Turn 1 gave a unique
        # remaining cut type in each case, up to reversing all arcs.
        X,T,Y = ([z.var() for _ in V] for _ in range(3))
        h = 5 if case==(0,1,5) else 4
        z.cl.append([T[0]])
        z.card(T,2,True)
        z.card(X,h,True)
        for u in V:
            x,t,y = X[u],T[u],Y[u]
            z.cl.extend(([x,t,y],[-x,-t],[-t,-y],[-x,-y]))
            if u:
                z.cl.append([-t,same[0,u]])
            for v in V:
                if u==v:
                    continue
                z.cl.extend(([-t,-X[v],a[u,v]],[-y,-X[v],-a[u,v]]))
                if h==5:
                    z.cl.append([-t,-Y[v],-a[u,v]])
        # h=5: the X indegree cap 19 and Y outdegree cap 39 are
        # saturated by (3,4,4,4,4) and (4,5,5,5,5,5,5,5).
        # h=4: the X indegree cap 14 is saturated by (3,3,4,4).
        # Thus all T->X arcs are forced; when h=5 no T->Y arc exists.
        ex,ey = [],[]
        for u in V:
            b = z.var()
            ex.append(b)
            hi(u,9,-X[u])
            hi(u,8,-X[u],b)
            lo(u,5,-T[u])
            hi(u,7,-T[u])
            if h==5:
                c = z.var()
                ey.append(c)
                lo(u,4,-Y[u])
                lo(u,5,-Y[u],c)
            else:
                lo(u,5,-Y[u])
                hi(u,7,-Y[u])
        z.card(ex,1 if h==5 else 2)
        if ey:
            z.card(ey,1)
    return z,a

def ham(out):
    F = [0]*(1<<15)
    F[1] = 1
    for S in range(1,1<<15,2):
        e = F[S]
        while e:
            b = e&-e
            e -= b
            t = out[b.bit_length()-1]&~S
            while t:
                j = t&-t
                t -= j
                F[S|j] |= j
    pred = [sum(1<<v for v in V if out[v]>>u&1) for u in V]
    end = F[-1]&pred[0]
    if not end:
        return None
    S = (1<<15)-1
    rev = []
    while S!=1:
        b = end&-end
        u = b.bit_length()-1
        rev.append(u)
        S ^= b
        end = F[S]&pred[u]
        assert end
    cycle = [0]+rev[::-1]
    assert len(set(cycle))==15 and all(out[u]>>v&1 for u,v in zip(cycle,cycle[1:]+[0]))
    return cycle

def replay(z,proof):
    # Independent engine, propagation only. Ignoring deletions keeps a
    # superset of validated clauses and is sound for RUP. Do not count
    # UNSAT unless an empty clause has also passed this test.
    additions = 0
    empty = False
    root_conflict = False
    with Minisat22(bootstrap_with=z.cl) as checker:
        for line in proof:
            tok = line.split()
            if not tok or tok[0]=="d":
                continue
            assert tok[-1]=="0"
            c = [int(x) for x in tok[:-1]]
            if not root_conflict:
                ok,_ = checker.propagate(assumptions=[-x for x in c])
                assert not ok, ("non-RUP addition",additions,c)
                root_conflict = not checker.add_clause(c,no_return=False)
            additions += 1
            empty |= not c
    assert empty, "proof did not derive the empty clause"
    return additions

start = monotonic()
stats = {c:Counter() for c in cases}
digest = {c:sha256() for c in cases}
for i,sh in enumerate(shapes):
    s,exc = exchanges(sh)
    for case in cases:
        z,a = instance(case,s,exc)
        with Glucose4(bootstrap_with=z.cl,with_proof=True) as g:
            g.conf_budget(60000)
            res = g.solve_limited()
            if res is None:
                stats[case]["budget"] += 1
                print("UNRESOLVED",case,sh,flush=True)
                continue
            if res:
                m = set(g.get_model())
                out = [sum(1<<v for v in V if v!=u and a[u,v] in m) for u in V]
                peers = [tuple(v for v in V if v==u or not ((out[u]>>v|out[v]>>u)&1)) for u in V]
                assert len(set(peers))==5 and all(len(p)==3 and all(peers[v]==p for v in p) for p in peers)
                assert all(not ((out[u]>>v)&(out[v]>>u)&1) for u,v in combinations(V,2))
                ms = [min(d,12-d) for d in map(int.bit_count,out)]
                score = sum((24,24,15,8,3,0,0)[d] for d in ms)
                cycle = ham(out)
                stats[case]["SAT, DP Hamiltonian" if cycle else "SAT, DP non-Hamiltonian"] += 1
                print("SURVIVOR",case,sh,"rows",out,"semidegrees",ms,"score",score,"DP cycle",cycle,flush=True)
                continue
            proof = g.get_proof()
        n = replay(z,proof)
        stats[case]["replayed UNSAT"] += 1
        stats[case]["RUP additions"] += n
        stats[case]["proof lines"] += len(proof)
        d = digest[case]
        d.update((repr(sh)+"\n").encode())
        d.update(("\n".join(proof)+"\n").encode())
    if (i+1)%5==0:
        print("shapes finished",i+1,"seconds",round(monotonic()-start,1),flush=True)

for c in cases:
    print("RESULT",c,dict(stats[c]),"proof SHA-256",digest[c].hexdigest())
```
