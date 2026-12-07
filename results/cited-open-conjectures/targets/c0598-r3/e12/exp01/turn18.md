```python
from itertools import combinations, product
from collections import Counter
import time
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Verify the six additional cells independently of the previous census.
# Relax the common-component requirement and require only the first
# pair's hole. UNSAT for this relaxation suffices for exclusion.
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m -= z

def check_proof(F, deadline):
    with Solver(name="g4", bootstrap_with=F, with_proof=True) as solver:
        while time.monotonic() < deadline:
            solver.conf_budget(1200)
            res = solver.solve_limited()
            if res is not None:
                break
        else:
            return "proof timeout", 0
        assert res is False
        proof = solver.get_proof()
    count = 0
    with Solver(name="g3", bootstrap_with=F) as checker:
        for line in proof:
            if line.startswith("d"):
                continue
            if count % 256 == 0 and time.monotonic() > deadline:
                return "checker timeout", count
            c = list(map(int, line.split()))
            assert c.pop() == 0
            assert not checker.propagate(assumptions=[-x for x in c])[0]
            checker.add_clause(c)
            count += 1
        assert not checker.propagate()[0]
    return "verified RUP", count

def verify(a,b,seconds):
    deadline = time.monotonic()+seconds
    n = 24
    d = a+b
    A,B,O = range(a),range(a,d),range(d,n)
    pool = IDPool()
    s = Solver(name="cadical195")
    F = []
    def raw(c):
        F.append(c)
        s.add_clause(c)
    one = pool.id()
    raw([one])
    fix = {one:True}
    E = [[one]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        x = pool.id()
        E[i][j] = E[j][i] = x
        if i<a<=j<d:
            val = True
        elif (a,b)==(2,2) and i<d:
            # All four anchors have five free incidences, exactly the
            # twenty needed to dominate the twenty outsiders.
            val = j>=d and (j-d)//5==i
        elif i<d<=j<2*d:
            val = j-d==i
        elif i<a and b==6 and (j<a or j>=2*d):
            val = False
        elif a<=i<d and a==6 and (j<d or j>=2*d):
            val = False
        else:
            continue
        fix[x] = val
        raw([x if val else -x])
    def clause(ls):
        c = []
        for l in ls:
            q = fix.get(abs(l))
            if q is None:
                c.append(l)
            elif q==(l>0):
                return
        raw(c)
    memo = {}
    def witness(*ls):
        t = []
        for l in ls:
            q = fix.get(abs(l))
            if q is None:
                t.append(l)
            elif q!=(l>0):
                return -one
        key = tuple(sorted(set(t)))
        if len(key)<2:
            return key[0] if key else one
        if key not in memo:
            z = memo[key] = pool.id()
            for l in key:
                raw([-z,l])
        return memo[key]
    def bound(xs,k):
        if k<0:
            raw([])
        elif len(xs)>k:
            for c in CardEnc.atmost(xs,k,vpool=pool).clauses:
                raw(c)
    for i in range(n):
        xs = [E[i][j] for j in range(n) if i!=j]
        bound([x for x in xs if x not in fix],7-sum(fix.get(x,False) for x in xs))
    for w in O:
        clause([E[i][w] for i in range(d)])
    def lex(X,Y):
        pref = []
        for x,y in zip(X,Y):
            if x==y:
                continue
            clause(pref+[-x,y])
            z = pool.id()
            clause([-z,x,y]);clause([-z,-x,-y])
            pref.append(z)
    if (a,b)==(2,2):
        for owner in range(d):
            group = range(d+5*owner,d+5*(owner+1))
            for i,j in combinations(group,2):
                W = [w for w in O if w not in (i,j)]
                lex([E[i][w] for w in W],[E[j][w] for w in W])
    else:
        for S in (A,B):
            for i,j in combinations(S,2):
                W = [w for w in S if w not in (i,j)]
                lex([E[i][w] for w in W],[E[j][w] for w in W])
        for u in range(2*d,n-1):
            W = range(d-1,-1,-1)
            lex([E[i][u] for i in W],[E[i][u+1] for i in W])

    IJ = list(combinations(range(6),2))
    def forbid(P):
        clause([(-1 if j==i+1 else 1)*E[P[i]][P[j]] for i,j in IJ])
    yes,opt = [0]*n,[0]*n
    for i,j in combinations(range(n),2):
        q = fix.get(E[i][j])
        if q is False:
            continue
        row = yes if q else opt
        row[i] |= 1<<j
        row[j] |= 1<<i
    full = (1<<n)-1
    def seed(P,free,k):
        if len(P)==6:
            if P[0]<P[-1]:
                forbid(P)
            return
        u = P[-1]
        for v in bits(free & (yes[u] | (opt[u] if k else 0))):
            seed(P+(v,),free & ~(yes[u]|1<<v),k-(not (yes[u]>>v & 1)))
    for u in range(n):
        seed((u,),full^(1<<u),2)

    pairs = list(product(A,B))
    p0 = pairs[0]
    H = {u:pool.id() for u in O if all(fix.get(E[i][u]) is not True for i in p0)}
    raw(list(H.values()));bound(list(H.values()),6)
    for u,m in H.items():
        for i in p0:
            clause([-m,-E[i][u]])
        L = [witness(H[v],E[u][v]) for v in H if v!=u]
        for j in range(len(L)):
            clause([-m]+L[:j]+L[j+1:])

    Q = [{r:pool.id() for r in O} for t in range(n)]
    need = [{r:pool.id() for r in O} for t in range(n)]
    for t in range(n):
        raw(list(Q[t].values()))
        for r in O:
            clause([-Q[t][r],-E[t][r]])
            for S in (A,B):
                clause([-Q[t][r]]+[-E[i][r] for i in S])
            for z in range(n):
                clause([-Q[t][r],-E[t][z],need[z][r]])
    used = set()
    def rule(t,p):
        used.add((t,p))
        i,j = p
        W = {}
        for w in O:
            factors = [Q[t][w],-E[i][w],-E[j][w]]
            if t<d:
                factors.append(Q[p[int(t>=a)]][w])
            W[w] = witness(*factors)
        for r in O:
            clause([-need[t][r]]+[witness(E[r][w],W[w]) for w in O])
    for t in (0,d-1):
        for p in pairs:
            rule(t,p)
    stats = Counter()
    while time.monotonic()<deadline:
        s.conf_budget(500)
        ans = s.solve_limited()
        if ans is None:
            continue
        if not ans:
            s.delete()
            return check_proof(F,deadline),len(F),dict(stats)
        model = s.get_model()
        stats["models"] += 1
        g = [sum(1<<v for v in range(n) if v!=u and model[E[u][v]-1]>0) for u in range(n)]
        N = [m|1<<u for u,m in enumerate(g)]
        cnt = 0
        def path(P,free):
            nonlocal cnt
            if len(P)==6:
                if P[0]<P[-1]:
                    forbid(P);cnt+=1
                return
            u = P[-1]
            for v in bits(free & g[u]):
                if cnt>=320:
                    return
                path(P+(v,),free & ~g[u])
        for u in range(n):
            if cnt>=320:
                break
            path((u,),full^(1<<u))
        stats["path cuts"] += cnt
        I = [u for u,m in H.items() if model[m-1]>0]
        for u in I:
            K = [v for v in I if g[u]>>v & 1]
            assert len(K)>=2
            for L in combinations(K,3):
                clause([-H[u]]+[-H[w] for w in L]+[-E[u][w] for w in L])
                cnt += 1
            for v,w in combinations(K,2):
                if u<v<w and g[v]>>w & 1:
                    clause([-H[u],-H[v],-H[w],-E[u][v],-E[u][w],-E[v][w]])
                    cnt += 1
        state = [sum(1<<r for r in O if model[Q[t][r]-1]>0) for t in range(n)]
        viol = []
        for t in range(n):
            origin = 0
            for z in bits(N[t]):
                origin |= state[z]
            for p in pairs:
                if (t,p) in used:
                    continue
                dest = state[t] & ~(g[p[0]]|g[p[1]])
                if t<d:
                    dest &= state[p[int(t>=a)]]
                pred = 0
                for w in bits(dest):
                    pred |= N[w]
                bad = (origin & ~pred).bit_count()
                if bad:
                    viol.append((bad,t,p))
        for _,t,p in sorted(viol,reverse=True)[:8]:
            rule(t,p);cnt+=1
        if not cnt:
            s.delete()
            return "relaxation admits model",g,dict(stats)
    s.delete()
    return "timeout",len(F),dict(stats)

cases = [(2,2),(6,6),(5,6),(4,6),(5,5),(4,4)]
deadline = time.monotonic()+278
for j,(a,b) in enumerate(cases):
    print((a,b),verify(a,b,(deadline-time.monotonic())/(len(cases)-j)),flush=True)
```
