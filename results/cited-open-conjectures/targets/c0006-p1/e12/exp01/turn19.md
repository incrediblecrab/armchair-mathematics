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
A, B = (0,0,4), (0,1,3)
live = {A,B}
walk = (0,7,1,6,2,5,3,4)

# Only e_red=171 remains: the 129 blue edges meet the ordered
# extremal bound exactly. Inner peeling deletes the smallest successor
# in each row, then the greatest predecessor in each column, alternately.
# An edge surviving h-1 rounds has span >=h and supports an h-edge
# inward path (left start for odd h, right start for even h). Thus
# round h deletes <=25-h edges, with no survivors after six rounds.
# Equality forces EVERY eligible row/column to delete an edge.
def build(t, allowed, depth):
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
    def edge(i,j): return (i,j) if i<j else (j,i)

    C,G,W=[],[],[]
    n=3
    for i,k in enumerate(t):
        H=list(range(n,n+6-k)); n+=6-k
        U=list(range(n,n+k)); n+=k
        Y=list(range(n,n+k)); n+=k
        C.extend((set(H+U+[i]),set(H+Y+[i])))
        W.append(H[:2]); G.extend((H[:2],H[2:],U,Y))
    assert n==25
    fr,fb,arcs=set(),set(),set()
    for i in range(3):
        for v in V:
            if i==v: continue
            if v in C[2*((i+1)%3)]: arcs.add((i,v)); fr.add(edge(i,v))
            elif v in C[2*((i+2)%3)+1]: arcs.add((v,i)); fr.add(edge(i,v))
            else: fb.add(edge(i,v))
    for Q in C: fb.update(combinations(sorted(Q),2))
    assert not fr&fb
    R=[[-K]*25 for _ in V]
    O=[[-K]*25 for _ in V]
    D,L={},{}
    for a,b in E:
        r=R[a][b]=R[b][a]=K if (a,b) in fr else -K if (a,b) in fb else var()
        d=D[a,b]=K if (a,b) in arcs else -K if (b,a) in arcs else var()
        O[a][b],O[b][a]=meet(r,d),meet(r,-d)
        z=var(); L[a,b],L[b,a]=z,-z

    F,H={},{}
    for d in (0,1):
        loss=[]
        for v in V:
            q=count((O[v][u] if d==0 else O[u][v] for u in V),8)
            add(-q[8]); F[v,d],H[v,d]=q[7],q[6]
            loss.extend(-x for x in q[1:8])
        q=count(loss,5)
        add(q[4]); add(-q[5])
    sat=[meet(F[v,0],F[v,1]) for v in V]
    for g in G:
        for i,j in zip(g,g[1:]):
            add(-sat[j],sat[i]); add(-sat[j],L[i,j]); add(sat[i],L[i,j])

    flip=K if t==A else var()
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        add(-L[a,b],-L[b,c],L[a,c]); add(L[a,b],L[b,c],-L[a,c])
        if sum(R[i][j]!=-K for i,j in es)<2: continue
        cw=var()
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            add(-L[i,j],-L[j,k],cw); add(L[i,j],L[j,k],-cw)
        z=cw
        if flip!=K:
            z=var()
            add(-cw,-flip,z); add(cw,flip,z)
            add(-cw,flip,-z); add(cw,-flip,-z)
        for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
            add(-R[i][k],-R[j][k],-z,d); add(-R[i][k],-R[j][k],z,-d)
        if all(R[i][j]!=-K for i,j in es):
            for i,j,k in permutations((a,b,c)): add(-O[i][j],-O[j][k],-O[i][k])

    witness={}
    for v in V:
        opts=[]
        for w in (W[v] if v<3 else V):
            if w==v or R[v][w]==K or any(v in Q and w not in Q for Q in C): continue
            z=witness[v,w]=K if v<3 else var()
            opts.append(z); add(-z,-R[v][w])
            for u in V:
                if u!=v:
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

    ds=sorted({d for w in allowed for d in w})
    lab={}
    for i,j in E:
        if R[i][j]==-K: continue
        q=count((meet(R[i][v],R[j][v]) for v in V),8)
        for d in ds: lab[i,j,d]=meet(q[7-d],-q[8-d])
        for a,b in ((i,j),(j,i)):
            pre=[-lab[i,j,0],-O[a][b]]
            add(*pre,F[a,1]); add(*pre,F[b,0])
            for v in V:
                if v not in (a,b):
                    add(*pre,-O[v][a],O[b][v]); add(*pre,-O[b][v],O[v][a])
    pats=sorted({w for tt in allowed for w in permutations(tt)})
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        g=meet(sat[a],sat[b],sat[c],*(R[i][j] for i,j in es))
        opts=[meet(*(lab[i,j,k] for (i,j),k in zip(es,w))) for w in pats]
        add(-g,*opts)
        for v in V:
            if v not in (a,b,c): add(-g,R[a][v],R[b][v],R[c][v])

    distinct=sorted({tuple(sorted(Q)) for Q in C})
    for Q in distinct:
        X=sorted(set(V)-set(Q))
        deg={x:count((R[x][v] for v in Q),7) for x in X}
        pos={}
        for u in Q:
            q=count((L[v,u] for v in Q if v!=u),6)
            pos[u]=[meet(a,-b) for a,b in zip(q,q[1:])]
        for x in X:
            add(deg[x][1])
            for y in Q:
                hitone=meet(-deg[x][2],R[x][y])
                if hitone==-K: continue
                newQ=set(Q)-{y}|{x}
                for v in newQ:
                    for w in V:
                        if w not in newQ and (v,w) in witness:
                            add(-hitone,-witness[v,w])
            q=count((L[v,x] for v in Q),7)
            hit=[var() for _ in Q]
            for u in Q:
                for j,z in enumerate(pos[u]): add(-z,-hit[j],R[x][u])
            for j in range(8):
                ix=walk.index(j)
                ns=[walk[k] for k in (ix-1,ix+1) if 0<=k<8]
                add(-q[j],q[j+1],*(hit[k-(k>j)] for k in ns))
        for x,y in combinations(X,2): add(deg[x][2],deg[y][2],R[x][y])
        for Q2 in distinct:
            Y=sorted(set(Q2)-set(Q))
            for h in range(2,len(Y)+1):
                k=comb(h,2)
                add(-count((-deg[y][j] for y in Y for j in range(1,h+1)),k+1)[k+1])

    blues=[(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
    initial={e:meet(L[e],-R[e[0]][e[1]]) for e in blues}
    # Ordinary standard-AP8 clauses, independent of extremal peeling.
    old=initial
    for h in range(2,8):
        new={e:var() for e in blues} if h<7 else {}
        for (i,j),q in old.items():
            for v in V:
                if v in (i,j): continue
                e=(v,j) if h%2==0 else (i,v)
                if e in initial:
                    add(-q,-L[i,v],-L[v,j],R[e[0]][e[1]],*([new[e]] if h<7 else []))
        old=new

    # Every active blue edge competes for deletion with edges on its
    # own line. The selected minimum/maximum is unique by strict order.
    ranks={(v,side):count((L[v,w] if side else L[w,v] for w in V if w!=v),depth)
           for v in V for side in (0,1)}
    old=initial
    for h in range(1,depth+1):
        new={}
        row=h%2
        for v in V:
            candidates={w:(v,w) if row else (w,v) for w in V if w!=v}
            candidates={w:e for w,e in candidates.items() if e in old}
            choices=[]
            for w,e in candidates.items():
                z=var()
                choices.append(z)
                add(-z,old[e])
                for u,f in candidates.items():
                    if u!=w: add(-z,-old[f],L[w,u] if row else L[u,w])
                if h<depth: new[e]=meet(old[e],-z)
            add(-ranks[v,row][h],*choices)
        old=new
    cm.cache_clear()
    return cnf,R,L

def certify(R,L,model):
    yes={x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order=sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    r=[[holds(R[i][j]) for j in order] for i in order]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a] for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f] or
               r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    mask=sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])
    print("CANDIDATE lex pairs bit 0 first",hex(mask),"MC4",rc,"/",comb(25,4),
          "standard AP8",bc,"/",comb(25,8),flush=True)
    assert rc==bc==0 and mask.bit_count()==171

def check(cnf,proof):
    with Solver(name="m22",bootstrap_with=cnf) as m:
        steps=0
        for line in proof:
            if line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if m.propagate(assumptions=[-x for x in c])[0]: return False,steps
            steps+=1
            if not c: return True,steps
            m.add_clause(c)
            if steps%1024==0 and monotonic()-start>282: return None,steps
        return not m.propagate()[0],steps

# First check A: once A is gone, every saturated triangle at this
# edge level must have exactly the three DIFFERENT defects in B.
found=False
for depth,seconds in ((2,23),(6,37),(1,52)):
    for t in (A,B):
        if t not in live or found or monotonic()-start>257: continue
        cnf,R,L=build(t,live,depth)
        with Solver(name="g4",with_proof=True,bootstrap_with=cnf) as s:
            ans=None
            deadline=min(start+259,monotonic()+seconds)
            while ans is None and monotonic()<deadline:
                s.conf_budget(3000); ans=s.solve_limited()
            if ans is True:
                certify(R,L,s.get_model()); found=True
            proof=s.get_proof() if ans is False else None
        if proof is not None:
            ok,n=check(cnf,proof)
            print("171 reds",t,"extremal peel depth",depth,"UNSAT, RUP",ok,
                  "checked additions",n,"clauses",len(cnf),
                  "s",round(monotonic()-start,1),flush=True)
            if ok: live.remove(t)
        else:
            print("171 reds",t,"extremal peel depth",depth,
                  "SAT" if ans else "UNKNOWN","s",round(monotonic()-start,1),flush=True)
    if found or not live or monotonic()-start>257: break
print("unchecked edge/profile branches",[(171,t) for t in sorted(live)],
      "counterexample",found)
```
