```python
from itertools import combinations, product
from collections import Counter
from hashlib import sha256
import time
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Fresh certificates for the nine requested cells. Retain every input
# clause (including separated constraints), discard the incremental
# solver, then verify a new solver's proof by reverse unit propagation.
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

def rup(F,end):
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as prover:
        while time.monotonic()<end:
            prover.conf_budget(1500)
            ans=prover.solve_limited()
            if ans is None:continue
            if ans:return ('SAT on replay',)
            proof=prover.get_proof()
            break
        else:return ('proof timeout',)
    with Solver(name='g3',bootstrap_with=F) as checker:
        count=0;skipped=0
        for line in proof:
            if count%256==0 and time.monotonic()>end:return ('checker timeout',count)
            if line.startswith('d'):continue
            lemma=list(map(int,line.split()))
            assert lemma.pop()==0
            conflict=not checker.propagate(assumptions=[-l for l in lemma])[0]
            if not conflict:
                skipped+=1
                continue
            checker.add_clause(lemma)
            count+=1
        verified=not checker.propagate()[0]
    return ('verified RUP' if verified else 'not certified',count,skipped)

def cell(a,b,limit):
    start=time.monotonic();end=start+limit
    n=24;d=a+b;ALL=(1<<n)-1;OUT=ALL^((1<<d)-1)
    A=range(a);B=range(a,d);O=range(d,n)
    pool=IDPool();s=Solver(name='cadical195');F=[]
    def raw(c):
        F.append(c);s.add_clause(c)
    one=pool.id();raw([one]);fixed={one:True}
    E=[[one]*n for _ in range(n)]
    for u,v in combinations(range(n),2):
        x=pool.id();E[u][v]=E[v][u]=x
        if u<a<=v<d:q=True
        elif u<d<=v<2*d:q=v==d+u
        elif u<a and b==6 and (v<a or v>=2*d):q=False
        else:continue
        fixed[x]=q;raw([x if q else -x])
    def clause(ls):
        c=[]
        for l in ls:
            q=fixed.get(abs(l))
            if q is None:c.append(l)
            elif q==(l>0):return
        raw(c)
    def bound(xs,k):
        if k<0:raw([])
        elif len(xs)>k:
            for c in CardEnc.atmost(xs,k,vpool=pool).clauses:raw(c)
    memo={}
    def witness(*ls):
        t=[]
        for l in ls:
            q=fixed.get(abs(l))
            if q is None:t.append(l)
            elif q!=(l>0):return -one
        key=tuple(sorted(set(t)))
        if len(key)<2:return key[0] if key else one
        if key not in memo:
            z=memo[key]=pool.id()
            for l in key:raw([-z,l])
        return memo[key]
    for u in range(n):
        xs=[E[u][v] for v in range(n) if v!=u]
        bound([x for x in xs if x not in fixed],7-sum(fixed.get(x,False) for x in xs))
    for w in range(2*d,n):clause([E[i][w] for i in range(d)])
    # Degree bounds and domination themselves imply the excess budget.
    # Only sort the extra columns; leave both shore graphs fully labeled.
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(range(d)):
            x,y=E[i][u],E[i][u+1];clause(prefix+[-x,y])
            z=pool.id();clause([-z,x,y]);clause([-z,-x,-y]);prefix.append(z)

    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        q=fixed.get(E[u][v])
        if q is False:continue
        g=yes if q else opt
        g[u]|=1<<v;g[v]|=1<<u
    IJ=list(combinations(range(6),2))
    def forbid(P):
        clause([(-1 if j==i+1 else 1)*E[P[i]][P[j]] for i,j in IJ])
    def seed(P,free,k):
        if len(P)==6:
            if P[0]<P[-1]:forbid(P)
            return
        u=P[-1]
        for v in bits(free&(yes[u]|(opt[u] if k else 0))):
            seed(P+(v,),free&~(yes[u]|1<<v),k-(not(yes[u]>>v&1)))
    for u in range(n):seed((u,),ALL^(1<<u),2)

    pairs=list(product(A,B))
    # Relaxation: require just one cross-pair's hole, jointly with all
    # guard-move constraints. Omitting the other holes cannot cause UNSAT.
    p=pairs[0];allowed=[u for u in O if all(fixed.get(E[i][u]) is not True for i in p)]
    H={u:pool.id() for u in allowed}
    raw(list(H.values()));bound(list(H.values()),6)
    for u,m in H.items():
        for i in p:clause([-m,-E[i][u]])
        ns=[witness(H[v],E[u][v]) for v in H if v!=u]
        for j in range(len(ns)):clause([-m]+ns[:j]+ns[j+1:])

    Q=[{r:pool.id() for r in O} for t in range(n)]
    need=[{r:pool.id() for r in O} for t in range(n)]
    for t in range(n):
        raw(list(Q[t].values()))
        for r in O:
            clause([-Q[t][r],-E[t][r]])
            for z in range(n):clause([-Q[t][r],-E[t][z],need[z][r]])
    used=set()
    def rule(t,p):
        used.add((t,p))
        W={}
        for w in O:
            ls=[Q[t][w],-E[p[0]][w],-E[p[1]][w]]
            if t<d:ls.append(Q[p[int(t>=a)]][w])
            W[w]=witness(*ls)
        for r in O:clause([-need[t][r]]+[witness(E[r][w],W[w]) for w in O])
    for t in (0,d-1):
        for p in pairs:rule(t,p)
    stat=Counter()
    while time.monotonic()<end:
        s.conf_budget(500);ans=s.solve_limited()
        if ans is None:continue
        if not ans:
            s.delete();cert=rup(F,end)
            return cert,len(F),dict(stat),len(used)
        model=s.get_model();stat['models']+=1;cnt=0
        g=[sum(1<<v for v in range(n) if v!=u and model[E[u][v]-1]>0) for u in range(n)]
        N=[x|1<<u for u,x in enumerate(g)]
        def path(P,free):
            nonlocal cnt
            if len(P)==6:
                if P[0]<P[-1]:forbid(P);cnt+=1
                return
            u=P[-1]
            for v in bits(free&g[u]):
                if cnt>=320:return
                path(P+(v,),free&~g[u])
        for u in range(n):
            if cnt>=320:break
            path((u,),ALL^(1<<u))
        stat['p6']+=cnt
        I=[u for u,m in H.items() if model[m-1]>0]
        for u in I:
            K=[v for v in I if g[u]>>v&1]
            assert len(K)>=2
            for L in combinations(K,3):
                clause([-H[u]]+[-H[w] for w in L]+[-E[u][w] for w in L]);cnt+=1
            for v,w in combinations(K,2):
                if u<v<w and g[v]>>w&1:
                    clause([-H[u],-H[v],-H[w],-E[u][v],-E[u][w],-E[v][w]]);cnt+=1
        state=[sum(1<<r for r in O if model[Q[t][r]-1]>0) for t in range(n)]
        violations=[]
        for t in range(n):
            origins=0
            for z in bits(N[t]):origins|=state[z]
            for p in pairs:
                if (t,p) in used:continue
                dest=state[t]&~(g[p[0]]|g[p[1]])
                if t<d:dest&=state[p[int(t>=a)]]
                pred=0
                for w in bits(dest):pred|=N[w]
                bad=(origins&~pred).bit_count()
                if bad:violations.append((bad,t,p))
        for _,t,p in sorted(violations,reverse=True)[:8]:rule(t,p);cnt+=1
        if not cnt:
            s.delete()
            return ('relaxation admits model',),len(F),g,len(used)
    s.delete()
    return ('timeout',),len(F),dict(stat),len(used)

cells=[(2,3),(3,3),(2,4),(3,4),(2,5),(3,5),(4,5),(2,6),(3,6)]
stop=time.monotonic()+279
for j,(a,b) in enumerate(cells):
    left=stop-time.monotonic()
    if left<=0:break
    print((a,b),cell(a,b,min(48,left/(len(cells)-j)*1.1)),flush=True)
```
