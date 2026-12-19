```python
from itertools import combinations
from collections import Counter
from multiprocessing import get_context
from time import monotonic, sleep
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

A = "ABCDE"
K = ("AB", "AC", "BE", "CD", "DE")
N = {a: {a} for a in A}
for a,b in K:
    N[a].add(b)
    N[b].add(a)

def score(w):
    R = [1]*len(w)
    best = 0
    for i in reversed(range(len(w))):
        l = 1
        for j in range(i+1,len(w)):
            if w[j] in N[w[i]]:
                l,R[j] = max(l,1+R[j]),max(R[j],1+l)
        best = max(best,l)
    return best

# In the three-letter projection onto N[a], a is the hub; the two
# other types are red to one another. Is avoidance on just these five
# projections already impossible? Do not impose full-word filters here.
def triples(t):
    m = 3*t
    w = [""]*m
    cnt = [0]*3
    cs = "ABC"  # A is the hub.
    hist = Counter()
    extreme = [Counter() for _ in range(t)]
    examples = {}
    def go(i):
        if i < m:
            for k in range(3):
                if cnt[k] < t:
                    cnt[k]+=1
                    w[i]=cs[k]
                    go(i+1)
                    cnt[k]-=1
            return
        s = "".join(w)
        v = score(s)
        hist[v] += 1
        if v == 2*t:
            pos = [[i for i,c in enumerate(s) if c==a] for a in cs]
            for r in range(t):
                rank = sum(pos[j][r] < pos[0][r] for j in (1,2))
                extreme[r][rank] += 1
                examples.setdefault((r+1,rank),s)
    go(0)
    print("triple",t,"exact maxima",sorted(hist.items()),
          "hub rank 0/1/2 among the three r-th occurrences for avoiding triples",
          [tuple(x[k] for k in range(3)) for x in extreme],
          "examples at median",[(k,w) for k,w in examples.items() if k[0]==(t+1)//2],
          flush=True)

def solve(t,wedge):
    n,q = 5*t,2*t
    pool=IDPool(start_from=2)
    new=pool.id
    cnf=[[1]]
    def add(*xs):
        if 1 not in xs:
            cnf.append([x for x in xs if x!=-1])
    X=[{a:new() for a in A} for i in range(n)]
    for row in X:
        add(*row.values())
        for u,v in combinations(row.values(),2): add(-u,-v)
    for a in A:
        cnf.extend(CardEnc.atmost([x[a] for x in X],bound=t,
                                 vpool=pool,encoding=EncType.seqcounter).clauses)
    add(X[0]["A"])
    for i in range(n):
        add(-X[i]["C"],*(X[j]["B"] for j in range(i)))
    # Exact first/last type orders from the already-tested outer-stub
    # condition, used only in the full-word searches.
    if not wedge:
        def impose_orders(rows,orders):
            flags=[new() for _ in orders]
            add(*flags)
            seen={c:-1 for c in A}
            for row in rows:
                for f,p in zip(flags,orders):
                    for a,b in zip(p,p[1:]):
                        add(-f,-row[b],seen[a])
                for a in A:
                    z=new()
                    add(-seen[a],z);add(-row[a],z);add(-z,seen[a],row[a])
                    seen[a]=z
        impose_orders(X,("ABDCE","ABDEC"))
        impose_orders(X[::-1],("DCEAB","DCEBA","DEABC","DEACB",
                               "DEBAC","DEBCA","DECAB","DECBA"))
    M,P={},{}
    for C in K:
        a,b=C
        m=M[C]=[new() for _ in X]
        p=P[C]=[]
        for i in range(n+1):
            lo,hi=max(0,q-(n-i)),min(i,q)
            p.append([1 if r<=lo else -1 if r>hi else new() for r in range(q+2)])
        for i,z in enumerate(m):
            add(-X[i][a],z);add(-X[i][b],z);add(-z,X[i][a],X[i][b])
            for r in range(1,q+1):
                u,v,h=p[i][r],p[i][r-1],p[i+1][r]
                add(-u,h);add(-v,-z,h);add(-h,u,v);add(-h,u,z)
    for S in ([N[a] for a in A] if wedge else [set(A)]):
        cliques=[C for C in K if set(C)<=S]
        B={}
        for i,j in combinations(range(n),2):
            z=B[i,j]=new()
            for a in A:
                ys=N[a]&S if a in S else set()
                add(-X[i][a],-z,*(X[j][c] for c in A if c in ys))
                if ys:
                    add(-X[i][a],z,*(X[j][c] for c in A if c not in ys))
        prev={}
        for h in range(2,q+2):
            odd=h%2
            cur={(i,j):(new() if h<=q else -1)
                 for i in range((h+1)//2-1,n)
                 for j in range(i+1,n-h//2+1)}
            for (i,j),f in cur.items():
                skip=(i,j+1) if odd else (i-1,j)
                pred=(i-1,j) if odd else (i,j+1)
                add(-cur.get(skip,-1),f)
                add(-B[i,j],-(1 if h==2 else prev.get(pred,-1)),f)
                allowed=q-h
                if allowed<0 or j-i-1<=allowed: continue
                end=i if odd else j
                for C in cliques:
                    p=P[C]
                    for r in range(allowed+1,q+1):
                        add(-f,-M[C][end],-p[j][r],p[i+1][r-allowed])
            prev=cur
    with Solver(name="cadical195",bootstrap_with=cnf) as s:
        del cnf
        start=monotonic()
        result=s.solve()
        tag="five triple projections only" if wedge else "full balanced word"
        if not result:
            print("UNSAT",tag,t,round(monotonic()-start,2),s.accum_stats()["conflicts"],flush=True)
            return
        model=set(s.get_model())
        w="".join(next(a for a in A if row[a] in model) for row in X)
        v=score(w)
        proj=[score("".join(c for c in w if c in N[a])) for a in A]
        assert all(w.count(a)==t for a in A) and max(proj)==q
        assert wedge or v==q
        print("SAT",tag,t,w,"triple maxima",proj,"full maximum",v,
              "VERIFIED COUNTEREXAMPLE" if v==q else "not a counterexample",flush=True)

if __name__=="__main__":
    ctx=get_context("fork")
    jobs=[(solve,(2,True),12),(solve,(3,True),16),(solve,(4,True),25),
          (solve,(9,False),75),(solve,(10,False),105),
          (solve,(5,True),45),(solve,(6,True),65),(solve,(11,False),90),
          (triples,(3,),10),(triples,(4,),20),(triples,(5,),70)]
    # Keep memory and CPU bounded on the shared runner.
    end=monotonic()+272
    live=[]
    while (live or jobs) and monotonic()<end:
        while jobs and len(live)<2:
            f,args,sec=jobs.pop(0)
            p=ctx.Process(target=f,args=args)
            p.start()
            live.append((p,f.__name__,args,monotonic()+sec))
        for item in live[:]:
            p,name,args,deadline=item
            if not p.is_alive():
                p.join()
                if p.exitcode: print("ERROR",name,args,p.exitcode,flush=True)
                live.remove(item)
            elif monotonic()>=deadline:
                p.terminate();p.join()
                print("UNKNOWN cutoff",name,args,flush=True)
                live.remove(item)
        sleep(.1)
    for p,name,args,_ in live:
        p.terminate();p.join()
        print("UNKNOWN batch cutoff",name,args,flush=True)
```
