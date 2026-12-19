```python
from itertools import combinations, permutations
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.formula import IDPool

# Independent replay: no previous UNSAT bitmap, edge-level result, or
# forbidden profile is imported. A profile is transferred to other
# triangles only after independently checking its refutation by RUP.
start = monotonic()
V = range(25)
E = list(combinations(V, 2))
T = list(combinations(V, 3))
profiles = [(1,1,1),(1,1,2),(0,1,2),(0,1,1),(0,0,0),(0,0,2),
            (0,2,2),(0,0,4),(0,1,3),(0,0,3),(0,0,1)]
assert set(profiles) == {(a,b,c) for a in range(5) for b in range(a,5)
                        for c in range(b,5) if a+b+c<=4}
walk = (0,7,1,6,2,5,3,4)

def encode(t, forbidden):
    pool = IDPool()
    var = pool.id
    K = var()
    cnf = [[K]]
    def add(*xs):
        if K not in xs:
            cnf.append([x for x in xs if x != -K])
    def meet(*xs):
        if -K in xs: return -K
        a = list(dict.fromkeys(x for x in xs if x != K))
        if not a: return K
        if len(a)==1: return a[0]
        if any(-x in a for x in a): return -K
        z = var()
        for x in a: add(-z,x)
        add(z,*(-x for x in a))
        return z
    def thresholds(xs,k):
        xs = list(xs)
        fixed = min(xs.count(K),k)
        old = [K]*fixed
        for x in xs:
            if abs(x)==K: continue
            new = [K]*fixed
            for j in range(fixed,min(k,len(old)+1)):
                a = old[j] if j<len(old) else -K
                b = old[j-1] if j else K
                if a==-K and b==K: z=x
                else:
                    z=var()
                    add(-a,z); add(-b,-x,z)
                    add(-z,a,b); add(-z,a,x)
                new.append(z)
            old=new
        return [K]+old+[-K]*(k-len(old)+1)
    def edge(i,j): return (i,j) if i<j else (j,i)

    classes,groups,kernels = [],[],[]
    n=3
    for i,k in enumerate(t):
        A=list(range(n,n+6-k)); n+=6-k
        U=list(range(n,n+k)); n+=k
        W=list(range(n,n+k)); n+=k
        classes.extend((set([i]+A+U),set([i]+A+W)))
        kernels.append(A[:2])
        groups.extend((A[:2],A[2:],U,W))
    groups.append(list(range(n,25)))
    assert n==21+sum(t)
    red,blue,arcs=set(),set(),set()
    for v in range(3):
        for x in V:
            if x==v: continue
            if x in classes[2*((v+1)%3)]: arcs.add((v,x)); red.add(edge(v,x))
            elif x in classes[2*((v+2)%3)+1]: arcs.add((x,v)); red.add(edge(v,x))
            else: blue.add(edge(v,x))
    for C in classes: blue.update(combinations(sorted(C),2))
    assert not red&blue

    R=[[-K]*25 for _ in V]
    O=[[-K]*25 for _ in V]
    L,D={},{}
    for a,b in E:
        r=R[a][b]=R[b][a]=K if (a,b) in red else -K if (a,b) in blue else var()
        d=D[a,b]=K if (a,b) in arcs else -K if (b,a) in arcs else var()
        O[a][b]=meet(r,d); O[b][a]=meet(r,-d)
        l=var(); L[a,b]=l; L[b,a]=-l

    F,H={},{}
    for h in (0,1):
        loss=[]
        for v in V:
            q=thresholds((O[v][u] if h==0 else O[u][v] for u in V),8)
            add(-q[8])
            F[v,h],H[v,h]=q[7],q[6]
            loss.extend(-x for x in q[1:8])
        # Each red edge is counted once in each direction.
        add(-thresholds(loss,5)[5])
    sat=[meet(F[v,0],F[v,1]) for v in V]
    for G in groups:
        for i,j in zip(G,G[1:]):
            add(-sat[j],sat[i])
            add(-sat[j],L[i,j]); add(sat[i],L[i,j])

    flip=var()
    for a,b,c in T:
        add(-L[a,b],-L[b,c],L[a,c]); add(L[a,b],L[b,c],-L[a,c])
        if sum(R[i][j]!=-K for i,j in ((a,b),(b,c),(a,c)))<2: continue
        cw=var()
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            add(-L[i,j],-L[j,k],cw); add(L[i,j],L[j,k],-cw)
        sign=var()
        add(-cw,-flip,sign); add(cw,flip,sign)
        add(-cw,flip,-sign); add(cw,-flip,-sign)
        for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
            add(-R[i][k],-R[j][k],-sign,d)
            add(-R[i][k],-R[j][k],sign,-d)
        if all(R[i][j]!=-K for i,j in ((a,b),(b,c),(a,c))):
            for i,j,k in permutations((a,b,c)):
                add(-O[i][j],-O[j][k],-O[i][k])

    # The common members of all full classes containing v include two
    # other names at degree 14, one at degree 13. At each named anchor
    # the two witnesses can be named first in its own common group.
    for v in V:
        opts=[]
        candidates=kernels[v] if v<3 else V
        for w in candidates:
            if w==v or R[v][w]==K or any(v in C and w not in C for C in classes):
                continue
            z=K if v<3 else var()
            opts.append(z)
            add(-z,-R[v][w])
            for u in V:
                if u==v: continue
                add(-z,-F[u,0],-O[u][v],O[u][w])
                add(-z,-F[u,1],-O[v][u],O[w][u])
        for h in (0,1): add(-F[v,h],-H[v,1-h],*opts)
        add(-sat[v],*opts)
        for j in range(len(opts)): add(-sat[v],*(opts[:j]+opts[j+1:]))

    eq={}
    for i,j in E:
        if R[i][j]==-K: continue
        q=thresholds((meet(R[i][v],R[j][v]) for v in V),8)
        for d in range(5): eq[i,j,d]=meet(q[7-d],-q[8-d])
        for a,b in ((i,j),(j,i)):
            pre=[-eq[i,j,0],-O[a][b],-sat[a],-sat[b]]
            for v in V:
                if v not in (a,b):
                    add(*pre,-O[v][a],O[b][v]); add(*pre,-O[b][v],O[v][a])
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        pre=[-sat[a],-sat[b],-sat[c]]+[-R[i][j] for i,j in es]
        for i,j in es: add(*pre,*(eq[i,j,d] for d in range(5)))
        for f in forbidden:
            for d in set(permutations(f)):
                add(*pre,*(-eq[i,j,k] for (i,j),k in zip(es,d)))

    distinct=sorted({tuple(sorted(C)) for C in classes})
    for A,B in combinations(distinct,2):
        Q=sorted(set(A)|set(B))
        k=comb(len(Q)-6,2)
        if k: add(thresholds((R[i][j] for i,j in combinations(Q,2)),k)[k])
    for C in distinct:
        pos={}
        for u in C:
            q=thresholds((L[v,u] for v in C if v!=u),6)
            for j in range(7): pos[u,j]=meet(q[j],-q[j+1])
        for x in V:
            if x in C: continue
            q=thresholds((L[v,x] for v in C),7)
            hit=[var() for _ in C]
            for j,z in enumerate(hit):
                for v in C: add(-pos[v,j],-z,R[x][v])
            for slot in range(8):
                ix=walk.index(slot)
                near=[walk[j] for j in (ix-1,ix+1) if 0<=j<8]
                add(-q[slot],q[slot+1],*(hit[k-(k>slot)] for k in near))

    B=[(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
    old={e:meet(L[e],-R[e[0]][e[1]]) for e in B}
    for tlen in range(2,8):
        new={e:var() for e in B} if tlen<7 else {}
        for (i,j),q in old.items():
            for v in V:
                if v in (i,j): continue
                e=(v,j) if tlen%2==0 else (i,v)
                if R[e[0]][e[1]]!=K:
                    add(-q,-L[i,v],-L[v,j],R[e[0]][e[1]],*([new[e]] if tlen<7 else []))
        old=new
    return cnf,R,L

def certify(R,L,model):
    yes={x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order=sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    r=[[holds(R[i][j]) for j in order] for i in order]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a] for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f] or
               r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    print("CANDIDATE lex pairs bit 0 first",hex(sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])),
          "MC4",rc,"/",comb(25,4),"standard AP8",bc,"/",comb(25,8),flush=True)
    assert rc==bc==0

def check(cnf,proof):
    # Ignoring deletions is sound for RUP. MiniSat never calls solve()
    # here: each clause is accepted solely on a unit-propagation conflict.
    m=Solver(name="m22",bootstrap_with=cnf)
    count=0
    try:
        for line in proof:
            if line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if m.propagate(assumptions=[-x for x in c])[0]:
                return False,count
            count+=1
            if not c: return True,count
            m.add_clause(c)
        return not m.propagate()[0],count
    finally:
        m.delete()

proved=[]
found=False
for secs in (4,13,38):
    for t in profiles:
        if t in proved: continue
        if monotonic()-start>257 or found: break
        cnf,R,L=encode(t,proved)
        s=Solver(name="g4",with_proof=True,bootstrap_with=cnf)
        until=min(start+259,monotonic()+secs)
        ans=None
        while ans is None and monotonic()<until:
            s.conf_budget(3000)
            ans=s.solve_limited()
        if ans is True:
            certify(R,L,s.get_model()); found=True
        if ans is False:
            proof=s.get_proof()
            s.delete()
            ok,steps=check(cnf,proof)
            print("profile",t,"UNSAT, RUP checked",ok,"additions checked",steps,
                  "input clauses",len(cnf),"prior checked",len(proved),
                  "s",round(monotonic()-start,1),flush=True)
            if ok: proved.append(t)
        else:
            s.delete()
            print("profile",t,"SAT" if ans else "UNKNOWN","s",round(monotonic()-start,1),flush=True)
    if found or len(proved)==11 or monotonic()-start>257: break
print("independently RUP-checked elimination order",proved,
      "remaining",[t for t in profiles if t not in proved],"counterexample",found)
```
