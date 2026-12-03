```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

start = monotonic()
V = range(25)
E = list(combinations(V,2))
T = list(combinations(V,3))
walk = (0,7,1,6,2,5,3,4)
A,B = (0,0,4),(0,1,3)
live = {e:{A,B} for e in range(171,176)}

# Work at exact edge levels, transferring only CHECKED exclusions at
# the same level. Add two stronger versions of the kernel constraints:
# (i) at an anchor, check every possible blue K7 in its known closed
# blue neighbourhood, not just the six designated classes;
# (ii) everywhere, a single red hit on a known K7 gives a replacement
# K7, to which exactly the same universal-witness constraint applies.
def build(t,alphabet,edges,ordered):
    P=IDPool()
    var=P.id
    K=var()
    cnf=[[K]]
    def add(*c):
        if K not in c: cnf.append([x for x in c if x!=-K])
    @lru_cache(None)
    def cm(a):
        if -K in a or any(-x in a for x in a): return -K
        if not a: return K
        if len(a)==1: return a[0]
        z=var()
        for x in a: add(-z,x)
        add(z,*(-x for x in a))
        return z
    def meet(*a): return cm(tuple(sorted(set(a)-{K})))
    def unary(seq,cap):
        xs=list(seq)
        k=min(cap,xs.count(K))
        old=[K]*k
        for bit in xs:
            if abs(bit)==K: continue
            new=[K]*k
            for j in range(k,min(cap,len(old)+1)):
                a=old[j] if j<len(old) else -K
                b=old[j-1] if j else K
                if a==-K and b==K: z=bit
                else:
                    z=var()
                    add(-a,z); add(-b,-bit,z); add(-z,a,b); add(-z,a,bit)
                new.append(z)
            old=new
        return [K]+old+[-K]*(cap-len(old)+1)
    def edge(i,j): return (i,j) if i<j else (j,i)
    cls,groups,ker=[],[],[]
    n=3
    for i,k in enumerate(t):
        H=list(range(n,n+6-k)); n+=6-k
        U=list(range(n,n+k)); n+=k
        W=list(range(n,n+k)); n+=k
        cls.extend((set(H+U+[i]),set(H+W+[i])))
        groups.extend((H[:2],H[2:],U,W))
        ker.append(H[:2])
    assert n==25
    fr,fb,arcs=set(),set(),set()
    for i in range(3):
        for v in V:
            if i==v: continue
            if v in cls[2*((i+1)%3)]: fr.add(edge(i,v)); arcs.add((i,v))
            elif v in cls[2*((i+2)%3)+1]: fr.add(edge(i,v)); arcs.add((v,i))
            else: fb.add(edge(i,v))
    for C in cls: fb.update(combinations(sorted(C),2))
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
    loss=175-edges
    for d in (0,1):
        missed=[]
        for v in V:
            q=unary((O[v][u] if d==0 else O[u][v] for u in V),8)
            add(-q[8]); F[v,d],H[v,d]=q[7],q[6]
            missed.extend(-x for x in q[1:8])
        q=unary(missed,loss+1)
        add(q[loss]); add(-q[loss+1])
    sat=[meet(F[v,0],F[v,1]) for v in V]
    add(-unary([-z for z in sat],2*loss+1)[2*loss+1])
    for G in groups:
        for i,j in zip(G,G[1:]):
            add(-sat[j],sat[i])
            if ordered: add(-sat[j],L[i,j]); add(sat[i],L[i,j])

    flip=K if t==A else var()
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if ordered:
            add(-L[a,b],-L[b,c],L[a,c]); add(L[a,b],L[b,c],-L[a,c])
            if sum(R[i][j]!=-K for i,j in es)>=2:
                cw=var()
                for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                    add(-L[i,j],-L[j,k],cw); add(L[i,j],L[j,k],-cw)
                z=cw
                if flip!=K:
                    z=var()
                    add(-cw,-flip,z);add(cw,flip,z)
                    add(-cw,flip,-z);add(cw,-flip,-z)
                for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
                    add(-R[i][k],-R[j][k],-z,d);add(-R[i][k],-R[j][k],z,-d)
        if all(R[i][j]!=-K for i,j in es):
            for i,j,k in permutations((a,b,c)): add(-O[i][j],-O[j][k],-O[i][k])

    distinct=sorted({tuple(sorted(C)) for C in cls})
    witnesses={}
    for v in V:
        opts=[]
        for w in (ker[v] if v<3 else V):
            if w==v or R[v][w]==K or any(v in C and w not in C for C in cls): continue
            z=witnesses[v,w]=K if v<3 else var()
            opts.append(z)
            add(-z,-R[v][w])
            for u in V:
                if u==v: continue
                add(-z,-F[u,0],-O[u][v],O[u][w])
                add(-z,-F[u,1],-O[v][u],O[w][u])
            if v<3:
                others=[u for u in V if u not in (v,w) and R[v][u]==-K]
                assert len(others)==9
                for Q in combinations(others,6):
                    add(*(R[i][j] for i,j in combinations(Q,2)))
        for d in (0,1): add(-F[v,d],-H[v,1-d],*opts)
        add(-sat[v],*opts)
        for j in range(len(opts)): add(-sat[v],*(opts[:j]+opts[j+1:]))

    for C in distinct:
        X=sorted(set(V)-set(C))
        deg={x:unary((R[x][v] for v in C),7) for x in X}
        for x in X:
            add(deg[x][1])
            for y in C:
                only=meet(-deg[x][2],R[x][y])
                if only==-K: continue
                Q=set(C)-{y}|{x}
                for v in Q:
                    for w in V:
                        if w not in Q and (v,w) in witnesses:
                            add(-only,-witnesses[v,w])
        for x,y in combinations(X,2): add(deg[x][2],deg[y][2],R[x][y])
        for C2 in distinct:
            Y=sorted(set(C2)-set(C))
            for h in range(2,len(Y)+1):
                k=comb(h,2)
                add(-unary((-deg[y][j] for y in Y for j in range(1,h+1)),k+1)[k+1])
        if ordered:
            pos={}
            for u in C:
                q=unary((L[v,u] for v in C if v!=u),6)
                pos[u]=[meet(a,-b) for a,b in zip(q,q[1:])]
            for x in X:
                q=unary((L[v,x] for v in C),7)
                hit=[var() for _ in C]
                for u in C:
                    for h,z in enumerate(pos[u]): add(-z,-hit[h],R[x][u])
                for j in range(8):
                    h=walk.index(j)
                    ns=[walk[k] for k in (h-1,h+1) if 0<=k<8]
                    add(-q[j],q[j+1],*(hit[k-(k>j)] for k in ns))

    ds=sorted({d for w in alphabet for d in w})
    lab={}
    for i,j in E:
        if R[i][j]==-K: continue
        q=unary((meet(R[i][v],R[j][v]) for v in V),8)
        for d in ds: lab[i,j,d]=meet(q[7-d],-q[8-d])
        for a,b in ((i,j),(j,i)):
            # Seven common reds already fill BOTH classes, whether or
            # not the endpoint itself is saturated.
            pre=[-lab[i,j,0],-O[a][b]]
            add(*pre,F[a,1]);add(*pre,F[b,0])
            for v in V:
                if v not in (a,b):
                    add(*pre,-O[v][a],O[b][v]);add(*pre,-O[b][v],O[v][a])
    pats=sorted({w for tt in alphabet for w in permutations(tt)})
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        g=meet(sat[a],sat[b],sat[c],*(R[i][j] for i,j in es))
        opts=[meet(*(lab[i,j,d] for (i,j),d in zip(es,w))) for w in pats]
        add(-g,*opts)
        for x in V:
            if x not in (a,b,c): add(-g,R[a][x],R[b][x],R[c][x])
    if ordered:
        blue=[(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
        old={e:meet(L[e],-R[e[0]][e[1]]) for e in blue}
        for h in range(2,8):
            new={e:var() for e in blue} if h<7 else {}
            for (i,j),q in old.items():
                for v in V:
                    if v in (i,j): continue
                    e=(v,j) if h%2==0 else (i,v)
                    if R[e[0]][e[1]]!=K:
                        add(-q,-L[i,v],-L[v,j],R[e[0]][e[1]],
                            *([new[e]] if h<7 else []))
            old=new
    cm.cache_clear()
    return cnf,R,L

def check(cnf,proof):
    with Solver(name="m22",bootstrap_with=cnf) as s:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]: return False,n
            n+=1
            if not c: return True,n
            s.add_clause(c)
            if n%2048==0 and monotonic()-start>282: return None,n
        return not s.propagate()[0],n

def certificate(R,L,model):
    yes={x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order=sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    r=[[holds(R[i][j]) for j in order] for i in order]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
           for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or
               r[c][f] or r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    print("CANDIDATE lex pairs bit 0 first",hex(sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])),
          "MC4",rc,"/",comb(25,4),"standard AP8",bc,"/",comb(25,8),flush=True)
    assert rc==bc==0

found=False
verified=[]
for ordered,sec in ((False,2),(True,9),(True,32)):
    for e in range(175,170,-1):
        for t in (B,A):
            if t not in live[e] or monotonic()-start>256 or found: continue
            cnf,R,L=build(t,live[e],e,ordered)
            with Solver(name="g4",with_proof=True,bootstrap_with=cnf) as s:
                ans=None
                end=min(start+259,monotonic()+sec)
                while ans is None and monotonic()<end:
                    s.conf_budget(1800); ans=s.solve_limited()
                if ans is True and ordered: certificate(R,L,s.get_model()); found=True
                proof=s.get_proof() if ans is False else None
            if proof is not None:
                ok,n=check(cnf,proof)
                print(e,t,"ordered",ordered,"RUP",ok,"additions",n,
                      "clauses",len(cnf),"s",round(monotonic()-start,1),flush=True)
                if ok:
                    verified.append((e,t,n))
                    live[e].remove(t)
            else:
                print(e,t,"ordered",ordered,"result",ans,
                      "s",round(monotonic()-start,1),flush=True)
    if found or not any(live.values()) or monotonic()-start>256: break
print("checked edge/profile branches",verified,"remaining",
      {e:sorted(ts) for e,ts in live.items() if ts},"counterexample",found)
```
