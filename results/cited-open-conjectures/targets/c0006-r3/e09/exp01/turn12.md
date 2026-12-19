```python
from itertools import combinations
from multiprocessing import get_context
from time import monotonic, sleep
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Measure how long a prefix of an alternating path is actually needed
# before one can finish inside a saturated two-type clique. H=2t+1 is
# exact. Smaller H giving UNSAT is a stronger, independently checkable
# restricted obstruction. No precomputed first/last orders are assumed.
A = "ABCDE"
K = ("AB", "AC", "BE", "CD", "DE")
N = {a:{a} for a in A}
for a,b in K:
    N[a].add(b)
    N[b].add(a)

def score(w):
    R=[1]*len(w)
    best=1
    for i in reversed(range(len(w))):
        l=1
        for j in range(i+1,len(w)):
            if w[j] in N[w[i]]:
                l,R[j]=max(l,1+R[j]),max(R[j],1+l)
        best=max(best,l)
    return best

def min_stub(w,t):
    # Independent verifier: a stub with h vertices and an incident clique
    # C wins iff fewer than h members of C have been spent outside (i,j).
    n=len(w)
    pc={C:[0] for C in K}
    for c in w:
        for C in K: pc[C].append(pc[C][-1]+int(c in C))
    prev=set()
    for h in range(2,2*t+2):
        odd=h%2
        cur=set()
        for i in range(n):
            for j in range(n-1,i,-1):
                sk=(i,j+1) if odd else (i-1,j)
                pr=(i-1,j) if odd else (i,j+1)
                if sk in cur or (w[j] in N[w[i]] and (h==2 or pr in prev)):
                    cur.add((i,j))
                    end=w[i] if odd else w[j]
                    if any(end in C and pc[C][i+1]+2*t-pc[C][j]<h for C in K):
                        return h
        prev=cur
    return None

def run(t,Hmax,limit):
    pool=IDPool(start_from=2)
    new=pool.id
    n,q=5*t,2*t
    clauses=[[1]]
    def add(*c):
        if 1 not in c: clauses.append([x for x in c if x!=-1])
    X=[{a:new() for a in A} for i in range(n)]
    for row in X:
        add(*row.values())
        for a,b in combinations(row.values(),2): add(-a,-b)
    for a in A:
        clauses.extend(CardEnc.atmost([row[a] for row in X],bound=t,vpool=pool,
                                     encoding=EncType.seqcounter).clauses)
    add(X[0]["A"])
    for i in range(n):
        add(-X[i]["C"],*(X[j]["B"] for j in range(i)))
    M={}
    L,R={},{}
    for C in K:
        a,b=C
        m=M[C]=[new() for i in range(n)]
        for row,z in zip(X,m):
            add(-row[a],z);add(-row[b],z);add(-z,row[a],row[b])
        def counters(seq):
            # Count only up to Hmax, since only small outside counts matter.
            P=[]
            H=min(q,Hmax)
            for i in range(n+1):
                lo,hi=max(0,q-(n-i)),min(i,q)
                P.append([1 if r<=lo else -1 if r>hi else new()
                          for r in range(H+1)])
            for i,z in enumerate(seq):
                for r in range(1,H+1):
                    u,v,k=P[i][r],P[i][r-1],P[i+1][r]
                    add(-u,k);add(-v,-z,k);add(-k,u,v);add(-k,u,z)
            return P
        L[C]=counters(m)
        R[C]=counters(m[::-1])[::-1]
    B={}
    for i,j in combinations(range(n),2):
        z=B[i,j]=new()
        for a in A:
            add(-X[i][a],z,*(X[j][c] for c in A if c not in N[a]))
            add(-X[i][a],-z,*(X[j][c] for c in A if c in N[a]))
    prev={}
    with Solver(name="cadical195",bootstrap_with=clauses) as s:
        clauses.clear()
        start=monotonic()
        last_sat=None
        for h in range(2,Hmax+1):
            odd=h%2
            cur={(i,j):new() for i in range((h+1)//2-1,n)
                              for j in range(i+1,n-h//2+1)}
            for (i,j),f in cur.items():
                skip=(i,j+1) if odd else (i-1,j)
                pred=(i-1,j) if odd else (i,j+1)
                g=1 if h==2 else prev.get(pred,-1)
                add(-cur.get(skip,-1),f)
                add(-B[i,j],-g,f)
                end=i if odd else j
                for C in K:
                    # f => using up at least h vertices of any clique
                    # containing the end. [u+v>=h] is h threshold clauses.
                    l,r=L[C][i+1],R[C][j]
                    for k in range(1,h+1):
                        add(-f,-M[C][end],l[k] if k<len(l) else -1,
                            r[h+1-k] if h+1-k<len(r) else -1)
            prev=cur
            s.append_formula(clauses);clauses.clear()
            # Skip intermediate solves at larger t; report the tested bounds.
            if t>8 and h not in (4,6,8,10,12,16,20,Hmax): continue
            if not s.solve():
                print("UNSAT stub depth",h,"t",t,"last SAT",last_sat,
                      "seconds",round(monotonic()-start,2),flush=True)
                return
            model=set(s.get_model())
            w="".join(next(a for a in A if row[a] in model) for row in X)
            v=score(w)
            b=min_stub(w,t)
            assert all(w.count(a)==t for a in A) and (b is None or b>h)
            assert (b is None)==(v==q)
            last_sat=h
            print("SAT stub depth",h,"t",t,"exact shortest winning stub",b,
                  "full maximum",v,"word",w if v==q or h==Hmax else "-",flush=True)
            if v==q:
                print("VERIFIED COUNTEREXAMPLE",t,w,"maximum",v,flush=True)
                return
            if monotonic()-start>limit: return

if __name__=="__main__":
    ctx=get_context("fork")
    jobs=[(3,7,10),(4,9,15),(5,11,20),(6,13,35),(7,15,45),(8,17,60),
          (12,25,155),(13,27,165)]
    live=[];stop=monotonic()+276
    while (jobs or live) and monotonic()<stop:
        while jobs and len(live)<2:
            args=jobs.pop(0)
            p=ctx.Process(target=run,args=args)
            p.start();live.append((p,args,monotonic()+args[-1]))
        for it in live[:]:
            p,args,deadline=it
            if not p.is_alive():
                p.join()
                if p.exitcode: print("ERROR",args,p.exitcode,flush=True)
                live.remove(it)
            elif monotonic()>=deadline:
                p.terminate();p.join()
                print("UNKNOWN cutoff",args,flush=True);live.remove(it)
        sleep(.1)
    for p,args,_ in live:
        p.terminate();p.join()
        print("UNKNOWN batch cutoff",args,flush=True)
```
