```python
import itertools as I, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def component(A,r,allowed):
    t=1<<r
    while True:
        u=t
        for j in bits(t): u|=A[j]&allowed
        if u==t: return t
        t=u

def copwin(A,t):
    while t.bit_count()>1:
        N={i:(A[i]|1<<i)&t for i in bits(t)}
        i=next((i for i in N if any(i!=j and N[i]&~N[j]==0 for j in N)),None)
        if i is None: return False
        t^=1<<i
    return True

def paths(A):
    f=(1<<len(A))-1
    def rec(p,avail):
        if len(p)==6:
            if p[0]<p[-1]: yield p
        else:
            v=p[-1]
            for j in bits(A[v]&avail):
                yield from rec(p+(j,),avail&~A[v])
    for i in range(len(A)):
        yield from rec((i,),f^(1<<i))

def run(G,d,common,limit):
    start=time.monotonic()
    A=tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
    n=len(A); f=(1<<n)-1; Q=tuple(range(n))
    h=n; u=n+1
    H=tuple(range(n+2,n+10-common))
    B=tuple(range(n+10-common,n+10-common+d))
    sides=(H,B); M=Q+H+B; allv=range(n+10-common+d)
    # Omit common neighbors and W-Q. None is a safe first exit
    # from Q while at least one guard remains on its home vertex.
    V=IDPool(); v=V.id; cnf=[]; Y=v(('true',)); cnf.append([Y])
    def clause(*ls):
        if Y not in ls: cnf.append([l for l in ls if l!=-Y])
    def edge(i,j):
        if i==j: return Y
        if i>j: i,j=j,i
        if j<n: return Y if A[i]>>j&1 else -Y
        if h in (i,j): return Y if (j if i==h else i) in H else -Y
        if u in (i,j): return Y if (j if i==u else i) in B else -Y
        return v(('e',i,j))
    def cap(lits,b):
        b-=lits.count(Y)
        lits=[l for l in lits if abs(l)!=Y]
        if b<0: clause()
        elif len(lits)>b: cnf.extend(CardEnc.atmost(lits,b,vpool=V,encoding=EncType.seqcounter).clauses)
    for i in M: cap([edge(i,j) for j in allv if i!=j],8)
    for S in sides:
        for a,b in zip(S,S[1:]):
            eq=Y
            for q in reversed(Q):
                x=edge(a,q); y=edge(b,q)
                clause(-eq,-x,y)
                t=v(('eq',a,q))
                clause(-eq,x,y,t); clause(-eq,-x,-y,t)
                eq=t
    N=[[j for j in Q if edge(i,j)==Y] for i in Q]
    def P(k,r): return v(('P',k,r))
    def R(k,r): return v(('R',k,r))
    def root(x): return (2,x)
    def chase(s,x,y): return (s,min(x,y),max(x,y))
    keys={root(x):(x,) for x in M}
    for s,S in enumerate(sides):
        for x,y in I.chain(I.combinations_with_replacement(Q,2),I.product(S,Q)):
            keys[chase(s,x,y)]=(x,y)
    for k,mob in keys.items():
        for r in Q:
            for c in mob: clause(-P(k,r),-edge(c,r))
            reply=[P(k,t) for t in N[r]]
            if k[0]!=2:
                for b in sides[k[0]]:
                    z=v(('out',k,r,b))
                    clause(-z,edge(b,r))
                    for c in mob: clause(-z,-edge(c,b))
                    reply.append(z)
            clause(-R(k,r),*reply)
    for x in M:
        clause(*(P(root(x),r) for r in Q))
        for y in M:
            if edge(x,y)!=-Y:
                for r in Q: clause(-P(root(x),r),-edge(x,y),R(root(y),r))
    for s,S in enumerate(sides):
        for y in Q:
            for r in Q:
                z=v(('anyrow',s,y,r))
                for b in S: clause(-z,R(chase(s,b,y),r))
                for x in M: clause(-P(root(x),r),-edge(x,y),z)
        for x in S+Q:
            for y in Q:
                for r in Q:
                    z=v(('batch',s,x,y,r))
                    for t in N[y]: clause(-z,R(chase(s,x,t),r))
        for x in S+Q:
            for y in Q:
                k=chase(s,x,y)
                for r in Q:
                    for t in S+Q:
                        if edge(x,t)!=-Y:
                            clause(-P(k,r),-edge(x,t),v(('batch',s,t,y,r)))
                    if x in S:
                        for t in N[y]: clause(-P(k,r),R(root(t),r))
    # If x stays fixed and the territory of r is cop-win, each retiring
    # guard must expose a private exit not seen by x, however it retires.
    statseen=set()
    def static(x,mask):
        if (x,mask) in statseen: return
        statseen.add((x,mask))
        pre=[] if x<n else [-edge(x,i) if mask>>i&1 else edge(x,i) for i in Q]
        rem=f&~mask
        while rem:
            T=component(A,next(bits(rem)),rem); rem^=T
            if not copwin(A,T): continue
            for s,S in enumerate(sides):
                esc=[]
                for b in S:
                    if edge(x,b)==Y: continue
                    z=v(('static',x,b,T))
                    clause(-z,-edge(x,b)); clause(-z,*(edge(b,t) for t in bits(T)))
                    esc.append(z)
                for r in bits(T): clause(-P(root(x),r),*pre,*esc)
    for x in Q: static(x,A[x]|1<<x)
    # For each B or H vertex, the exact Q-neighborhood must support a
    # robber against a parked roamer using Q and that vertex.
    good=[]
    for m in range(1<<n):
        L=tuple(a|((m>>i&1)<<n) for i,a in enumerate(A))+(m,)
        guard=L[:n]+(L[n]|1<<(n+1),1<<n)
        ok=next(paths(guard),None) is None
        if ok:
            N1=[a|1<<i for i,a in enumerate(L)]
            E=[f&~a for a in N1]
            while True:
                D=[sum(1<<r for r in Q if any(e>>j&1 for j in N[r])) for e in E]
                F=E.copy()
                for i,a in enumerate(N1):
                    for j in bits(a): F[i]&=D[j]
                if F==E: break
                E=F
            ok=all(E)
        if ok: good.append(m)
        else:
            for x in H+B: clause(*(-edge(x,i) if m>>i&1 else edge(x,i) for i in Q))
    for x in H+B:
        for m in good: static(x,m)
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        E={(i,j):edge(i,j) for i,j in I.combinations(allv,2)}
        iters=cuts=0
        seen=set()
        while sol.solve():
            iters+=1
            true=set(z for z in sol.get_model() if z>0)
            AA=[0]*len(allv)
            for (a,b),z in E.items():
                if z in true: AA[a]|=1<<b; AA[b]|=1<<a
            more=0
            for p in paths(AA):
                cl=[]
                for i,j in I.combinations(range(6),2):
                    z=edge(p[i],p[j])
                    if abs(z)!=Y: cl.append(-z if j==i+1 else z)
                k=tuple(sorted(cl))
                if k not in seen:
                    sol.add_clause(cl); seen.add(k); more+=1
            cuts+=more
            if not more:
                return 'LOCAL SURVIVOR',iters,cuts,tuple(AA)
            if time.monotonic()-start>limit:
                return 'BUDGET',iters,cuts,round(time.monotonic()-start,1)
        return 'UNSAT',iters,cuts,round(time.monotonic()-start,1)

atlas=nx.graph_atlas_g()
for j in (16,38,105,204):
    print("Q atlas",j,"d=8:",run(atlas[j],8,0,48),flush=True)
```
