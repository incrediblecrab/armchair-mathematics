```python
from itertools import combinations, product
from collections import Counter
from hashlib import sha256
import time
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m -= z

def replay(F, end):
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as prover:
        while time.monotonic() < end:
            prover.conf_budget(1000)
            ans = prover.solve_limited()
            if ans is not None:
                break
        else:
            return 'proof timeout', 0
        assert ans is False
        proof = prover.get_proof()
    checked = 0
    with Solver(name='g3', bootstrap_with=F) as checker:
        for line in proof:
            if line.startswith('d'):
                continue
            if checked % 512 == 0 and time.monotonic() >= end:
                return 'checker timeout', checked
            c = list(map(int, line.split()))
            assert c.pop() == 0
            if checker.propagate(assumptions=[-l for l in c])[0]:
                return 'non-RUP line', checked
            checker.add_clause(c)
            checked += 1
        assert not checker.propagate()[0]
    return 'verified RUP', checked

def cell(a, b, limit):
    start = time.monotonic()
    end = start + limit
    n = 24
    d = a+b
    A, B, O = range(a), range(a,d), range(d,n)
    FULL = (1<<n)-1
    pool = IDPool()
    s = Solver(name='cadical195')
    F = []
    def raw(c):
        F.append(c)
        s.add_clause(c)
    one = pool.id()
    raw([one])
    fix = {one: True}
    E = [[one]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        x = pool.id()
        E[i][j] = E[j][i] = x
        if i<a<=j<d:
            val = True
        elif i<d<=j<2*d:
            val = j==d+i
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
            elif q == (l>0):
                return
        raw(c)
    memo = {}
    def witness(*ls):
        t = []
        for l in ls:
            q = fix.get(abs(l))
            if q is None:
                t.append(l)
            elif q != (l>0):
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
        elif k<len(xs):
            for c in CardEnc.atmost(xs,k,vpool=pool).clauses:
                raw(c)
    for i in range(n):
        xs = [E[i][j] for j in range(n) if i!=j]
        bound([x for x in xs if x not in fix], 7-sum(fix.get(x,False) for x in xs))
    for w in range(2*d,n):
        clause([E[i][w] for i in range(d)])
    within = [E[i][j] for S in (A,B) for i,j in combinations(S,2)]
    dup = []
    for x in within:
        y = pool.id()
        raw([-x,y]); raw([x,-y])
        dup.append(y)
    bound(within+dup+[E[i][w] for i in range(d) for w in range(2*d,n)], 6*d-2*a*b)

    def lex(X,Y):
        pref = []
        for x,y in zip(X,Y):
            if x==y:
                continue
            clause(pref+[-x,y])
            z = pool.id()
            clause([-z,x,y]); clause([-z,-x,-y])
            pref.append(z)
    # A lexicographically least row-major shore adjacency matrix satisfies
    # each transposition comparison; private representatives move with owners.
    for S in (A,B):
        for i,j in combinations(S,2):
            W = [w for w in S if w not in (i,j)]
            lex([E[i][w] for w in W],[E[j][w] for w in W])
    for u in range(2*d,n-1):
        W = list(reversed(range(d)))
        lex([E[i][u] for i in W],[E[i][u+1] for i in W])

    IJ = list(combinations(range(6),2))
    def forbid(P):
        clause([(-1 if j==i+1 else 1)*E[P[i]][P[j]] for i,j in IJ])
    yes, opt = [0]*n, [0]*n
    for u,v in combinations(range(n),2):
        q = fix.get(E[u][v])
        if q is False:
            continue
        row = yes if q else opt
        row[u] |= 1<<v
        row[v] |= 1<<u
    def seed(P,free,k):
        if len(P)==6:
            if P[0]<P[-1]:
                forbid(P)
            return
        u=P[-1]
        for v in bits(free & (yes[u] | (opt[u] if k else 0))):
            seed(P+(v,),free & ~(yes[u]|1<<v),k-(not (yes[u]>>v & 1)))
    for u in range(n):
        seed((u,),FULL^(1<<u),2)

    pairs = list(product(A,B))
    marks = {}
    def hole(p):
        H = marks[p] = {u:pool.id() for u in O
                        if all(fix.get(E[i][u]) is not True for i in p)}
        raw(list(H.values())); bound(list(H.values()),6)
        for u,m in H.items():
            for i in p:
                clause([-m,-E[i][u]])
            L = [witness(H[v],E[u][v]) for v in H if v!=u]
            for j in range(len(L)):
                clause([-m]+L[:j]+L[j+1:])
        for i in range(d):
            if i in p:
                continue
            link = E[i][p[int(i>=a)]]
            cover = pool.id()
            for u,m in H.items():
                clause([link,cover,-m,-E[i][u]])
            for u,v in combinations(H,2):
                clause([-cover,-H[u],-H[v],-E[u][v],E[i][u],E[i][v]])
    hole(pairs[0])
    hole(pairs[-1])

    Q = [{r:pool.id() for r in O} for t in range(n)]
    need = [{r:pool.id() for r in O} for t in range(n)]
    for t in range(n):
        raw(list(Q[t].values()))
        for r in O:
            q = Q[t][r]
            clause([-q,-E[t][r]])
            # Some OLD cross-pair must have been safe at r.
            for S in (A,B):
                clause([-q]+[-E[i][r] for i in S])
            for z in range(n):
                clause([-q,-E[t][z],need[z][r]])
    used = set()
    def rule(t,p):
        used.add((t,p))
        i,j = p
        if t<a:
            W = {w:witness(Q[t][w],Q[i][w],-E[j][w]) for w in O}
        elif t<d:
            W = {w:witness(Q[t][w],Q[j][w],-E[i][w]) for w in O}
        else:
            W = {w:witness(Q[t][w],-E[i][w],-E[j][w]) for w in O}
        for r in O:
            clause([-need[t][r]]+[witness(E[r][w],W[w]) for w in O])
    for t in (0,d-1):
        for p in pairs:
            rule(t,p)
    stat = Counter()
    while time.monotonic()<end:
        s.conf_budget(500)
        ans = s.solve_limited()
        if ans is None:
            continue
        if not ans:
            s.delete()
            fingerprint = sha256()
            for c in F:
                fingerprint.update((' '.join(map(str,c))+' 0\n').encode())
            result = replay(F,end)
            return result, len(F), fingerprint.hexdigest(), dict(stat), round(time.monotonic()-start,2)
        model = s.get_model()
        stat['models'] += 1
        g = [sum(1<<v for v in range(n) if v!=u and model[E[u][v]-1]>0) for u in range(n)]
        N = [m|1<<u for u,m in enumerate(g)]
        count = 0
        def path(P,free):
            nonlocal count
            if len(P)==6:
                if P[0]<P[-1]:
                    forbid(P); count+=1
                return
            u=P[-1]
            for v in bits(free&g[u]):
                if count>=320:
                    return
                path(P+(v,),free&~g[u])
        for u in range(n):
            if count>=320:
                break
            path((u,),FULL^(1<<u))
        stat['path cuts']+=count
        for H in marks.values():
            I = [u for u,m in H.items() if model[m-1]>0]
            for u in I:
                K = [v for v in I if g[u]>>v&1]
                assert len(K)>=2
                for L in combinations(K,3):
                    clause([-H[u]]+[-H[w] for w in L]+[-E[u][w] for w in L])
                    count+=1
                for v,w in combinations(K,2):
                    if u<v<w and g[v]>>w&1:
                        clause([-H[u],-H[v],-H[w],-E[u][v],-E[u][w],-E[v][w]])
                        count+=1
        state = [sum(1<<r for r in O if model[Q[t][r]-1]>0) for t in range(n)]
        violations=[]
        for t in range(n):
            origins=0
            for z in bits(N[t]):
                origins |= state[z]
            for p in pairs:
                if (t,p) in used:
                    continue
                i,j=p
                dest=state[t]&~(g[i]|g[j])
                if t<d:
                    dest &= state[p[int(t>=a)]]
                pred=0
                for w in bits(dest):
                    pred |= N[w]
                bad=(origins&~pred).bit_count()
                if bad:
                    violations.append((bad,t,p))
        for _,t,p in sorted(violations,reverse=True)[:10]:
            rule(t,p); count+=1
        if not count:
            s.delete()
            return 'relaxation admits model, not a counterexample',g
    s.delete()
    return 'separation timeout',dict(stat)

stop=time.monotonic()+278
for j,(a,b) in enumerate([(2,5),(3,4),(3,5)]):
    print((a,b),cell(a,b,(stop-time.monotonic())/(3-j)),flush=True)
```
