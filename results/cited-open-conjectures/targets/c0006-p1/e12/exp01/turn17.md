```python
from itertools import combinations, permutations
from functools import lru_cache
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

start = monotonic()
V = range(25)
E = list(combinations(V,2))
T = list(combinations(V,3))
walk = (0,7,1,6,2,5,3,4)
alphabet = {(0,0,4),(0,1,3)}

# Zero neutral vertices is now compulsory at EVERY saturated triangle:
# both remaining profiles have sum four. Encode this directly, rather
# than making propagation derive it through three codegree counters.
# Also apply induced red density to every subset of two known blue
# cliques, and to each full clique plus two arbitrary outsiders.
def build(t, allowed, ordered):
    p=IDPool()
    var=p.id
    K=var()
    cnf=[[K]]
    def add(*xs):
        if K not in xs:
            cnf.append([x for x in xs if x!=-K])
    @lru_cache(None)
    def cm(a):
        if -K in a or any(-x in a for x in a): return -K
        if not a: return K
        if len(a)==1: return a[0]
        z=var()
        for x in a: add(-z,x)
        add(z,*(-x for x in a))
        return z
    def meet(*xs): return cm(tuple(sorted(set(xs)-{K})))
    def count(xs,k):
        xs=list(xs)
        fixed=min(k,xs.count(K))
        old=[K]*fixed
        for bit in xs:
            if abs(bit)==K: continue
            new=[K]*fixed
            for j in range(fixed,min(k,len(old)+1)):
                a=old[j] if j<len(old) else -K
                b=old[j-1] if j else K
                if a==-K and b==K: z=bit
                else:
                    z=var()
                    add(-a,z); add(-b,-bit,z)
                    add(-z,a,b); add(-z,a,bit)
                new.append(z)
            old=new
        return [K]+old+[-K]*(k-len(old)+1)
    def edge(a,b): return (a,b) if a<b else (b,a)

    C,G,W=[],[],[]
    n=3
    for i,k in enumerate(t):
        A=list(range(n,n+6-k)); n+=6-k
        U=list(range(n,n+k)); n+=k
        H=list(range(n,n+k)); n+=k
        C.extend((set(A+U+[i]),set(A+H+[i])))
        G.extend((A[:2],A[2:],U,H))
        W.append(A[:2])
    assert n==25
    fr,fb,arcs=set(),set(),set()
    for i in range(3):
        for v in V:
            if v==i: continue
            if v in C[2*((i+1)%3)]: fr.add(edge(i,v)); arcs.add((i,v))
            elif v in C[2*((i+2)%3)+1]: fr.add(edge(i,v)); arcs.add((v,i))
            else: fb.add(edge(i,v))
    for Q in C: fb.update(combinations(sorted(Q),2))
    assert not fr&fb
    R=[[-K]*25 for _ in V]
    O=[[-K]*25 for _ in V]
    D,L={},{}
    for a,b in E:
        r=R[a][b]=R[b][a]=K if (a,b) in fr else -K if (a,b) in fb else var()
        d=D[a,b]=K if (a,b) in arcs else -K if (b,a) in arcs else var()
        O[a][b]=meet(r,d); O[b][a]=meet(r,-d)
        if ordered:
            z=var(); L[a,b],L[b,a]=z,-z

    F,H={},{}
    for d in (0,1):
        loss=[]
        for v in V:
            q=count((O[v][u] if d==0 else O[u][v] for u in V),8)
            add(-q[8]); F[v,d],H[v,d]=q[7],q[6]
            loss.extend(-x for x in q[1:8])
        add(-count(loss,5)[5])
    sat=[meet(F[v,0],F[v,1]) for v in V]
    add(-count([-z for z in sat],9)[9])
    # Red adjacency lex leaders, not physical-rank leaders. These
    # interchangeable names have not yet been assigned physical ranks.
    for group in G:
        for i,j in zip(group,group[1:]):
            equal=K
            for v in V:
                if v in (i,j): continue
                a,b=R[i][v],R[j][v]
                add(-equal,-a,b)
                if a!=b:
                    z=var()
                    add(-equal,-a,-b,z); add(-equal,a,b,z)
                    equal=z

    flip=K if len(set(t))<3 else var()
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if ordered:
            add(-L[a,b],-L[b,c],L[a,c]); add(L[a,b],L[b,c],-L[a,c])
            if sum(R[i][j]!=-K for i,j in es)>=2:
                cw=var()
                for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                    add(-L[i,j],-L[j,k],cw); add(L[i,j],L[j,k],-cw)
                sign=cw if flip==K else var()
                if flip!=K:
                    add(-cw,-flip,sign);add(cw,flip,sign)
                    add(-cw,flip,-sign);add(cw,-flip,-sign)
                for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
                    add(-R[i][k],-R[j][k],-sign,d)
                    add(-R[i][k],-R[j][k],sign,-d)
        if all(R[i][j]!=-K for i,j in es):
            for i,j,k in permutations((a,b,c)): add(-O[i][j],-O[j][k],-O[i][k])

    for v in V:
        opts=[]
        for w in (W[v] if v<3 else V):
            if w==v or R[v][w]==K or any(v in Q and w not in Q for Q in C): continue
            z=K if v<3 else var()
            opts.append(z)
            add(-z,-R[v][w])
            for u in V:
                if u!=v:
                    add(-z,-F[u,0],-O[u][v],O[u][w])
                    add(-z,-F[u,1],-O[v][u],O[w][u])
        for h in (0,1): add(-F[v,h],-H[v,1-h],*opts)
        add(-sat[v],*opts)
        for j in range(len(opts)): add(-sat[v],*(opts[:j]+opts[j+1:]))

    ds=sorted({d for w in allowed for d in w})
    lab={}
    for i,j in E:
        if R[i][j]==-K: continue
        q=count((meet(R[i][v],R[j][v]) for v in V),8)
        for d in ds: lab[i,j,d]=meet(q[7-d],-q[8-d])
        for a,b in ((i,j),(j,i)):
            pre=[-lab[i,j,0],-O[a][b],-sat[a],-sat[b]]
            for v in V:
                if v not in (a,b):
                    add(*pre,-O[v][a],O[b][v]);add(*pre,-O[b][v],O[v][a])
    pats=sorted({w for t0 in allowed for w in permutations(t0)})
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        guard=meet(sat[a],sat[b],sat[c],*(R[i][j] for i,j in es))
        opts=[meet(*(lab[i,j,k] for (i,j),k in zip(es,w))) for w in pats]
        add(-guard,*opts)
        for v in V:
            if v not in (a,b,c): add(-guard,R[v][a],R[v][b],R[v][c])

    distinct=sorted({tuple(sorted(Q)) for Q in C})
    for Q in distinct:
        X=sorted(set(V)-set(Q))
        deg={x:count((R[x][v] for v in Q),7) for x in X}
        for x in X: add(deg[x][1])
        for x,y in combinations(X,2):
            # Nine vertices require >=3 reds. Each outsider hits Q
            # already, so singleton hitters are mutually red-adjacent.
            add(deg[x][2],deg[y][2],R[x][y])
        for B in distinct:
            Y=sorted(set(B)-set(Q))
            # For each Y' subset of Y, sum d_Q(y) >= binom(|Y'|+1,2).
            # Equivalent integer inequalities: sum (h-d_Q(y))_+
            # <= binom(h,2), since Y' is blue-independent in red.
            for h in range(2,len(Y)+1):
                bits=[-deg[y][i] for y in Y for i in range(1,h+1)]
                lim=comb(h,2)
                if lim<len(bits): add(-count(bits,lim+1)[lim+1])
        if ordered:
            where={}
            for u in Q:
                q=count((L[v,u] for v in Q if v!=u),6)
                where[u]=[meet(a,-b) for a,b in zip(q,q[1:])]
            for x in X:
                q=count((L[v,x] for v in Q),7)
                hit=[var() for _ in Q]
                for u in Q:
                    for j,z in enumerate(where[u]): add(-z,-hit[j],R[x][u])
                for j in range(8):
                    h=walk.index(j)
                    ns=[walk[k] for k in (h-1,h+1) if 0<=k<8]
                    add(-q[j],q[j+1],*(hit[k-(k>j)] for k in ns))
    if ordered:
        B=[(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
        old={e:meet(L[e],-R[e[0]][e[1]]) for e in B}
        for h in range(2,8):
            new={e:var() for e in B} if h<7 else {}
            for (i,j),q in old.items():
                for v in V:
                    if v in (i,j): continue
                    e=(v,j) if h%2==0 else (i,v)
                    if R[e[0]][e[1]]!=K:
                        add(-q,-L[i,v],-L[v,j],R[e[0]][e[1]],*([new[e]] if h<7 else []))
            old=new
    cm.cache_clear()
    return cnf,R,L

def verify(cnf,proof):
    with Solver(name="m22",bootstrap_with=cnf) as s:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            z=list(map(int,line.split()))
            assert z[-1]==0
            c=z[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]: return False,n
            n+=1
            if not c: return True,n
            s.add_clause(c)
            if n%2048==0 and monotonic()-start>283: return None,n
        return not s.propagate()[0],n

def certificate(R,L,model):
    yes={x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order=sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    r=[[holds(R[i][j]) for j in order] for i in order]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a] for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f]
               or r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    print("CANDIDATE lex pairs bit 0 first",hex(sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])),
          "MC4",rc,"/",comb(25,4),"standard AP8",bc,"/",comb(25,8),flush=True)
    assert rc==bc==0

found=False
for ordered,sec in ((False,5),(True,55),(True,65)):
    for t in ((0,0,4),(0,1,3)):
        if t not in alphabet or monotonic()-start>250 or found: continue
        cnf,R,L=build(t,alphabet,ordered)
        with Solver(name="g4",with_proof=True,bootstrap_with=cnf) as s:
            ans=None
            deadline=min(start+253,monotonic()+sec)
            while ans is None and monotonic()<deadline:
                s.conf_budget(3000); ans=s.solve_limited()
            proof=s.get_proof() if ans is False else None
            if ans is True and ordered: certificate(R,L,s.get_model()); found=True
        if proof is not None:
            ok,n=verify(cnf,proof)
            print("anchor",t,"ordered",ordered,"UNSAT, RUP checked",ok,
                  "checked additions",n,"clauses",len(cnf),"s",round(monotonic()-start,1),flush=True)
            if ok: alphabet.remove(t)
        else:
            print("anchor",t,"ordered",ordered,"result",ans,
                  "s",round(monotonic()-start,1),flush=True)
    if found or not alphabet or monotonic()-start>250: break
print("cumulative checked",11-len(alphabet),"remaining",sorted(alphabet),"counterexample",found)
```
