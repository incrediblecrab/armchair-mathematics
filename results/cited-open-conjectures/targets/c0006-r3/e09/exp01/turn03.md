```python
from itertools import permutations, combinations
from multiprocessing import get_context
from time import monotonic, sleep
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

A = "ABCDE"
K = ("AB", "AC", "BE", "CD", "DE")
blue = {a: {a} for a in A}
for a,b in K:
    blue[a].add(b)
    blue[b].add(a)

# Uniform-in-t test. For t >= 2d, retain the first d occurrences of
# each letter in P, and the last d in Q, reading Q right-to-left.
# If both cuts are no later than the dth occurrence of either member
# of a clique C on their respective sides, the cuts cannot cross, and
# no discarded C vertex lies outside them. A left-start stub of h
# vertices ending in C therefore extends to length at least
# h + 2t - (# C in the two exposed prefixes).
def stub(p,q,d,witness=False):
    m = len(p)
    E = [[0]*m for _ in range(m)]
    O = [[0]*m for _ in range(m)]
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            e = E[i-1][j] if i else 0
            o = O[i][j-1] if j else 1
            if b in blue[a]:
                e = max(e, 1 + (O[i][j-1] if j else 1))
                if i and E[i-1][j]:
                    o = max(o, 1 + E[i-1][j])
            E[i][j], O[i][j] = e,o
    for C in K:
        a,b = C
        ilim = min([i for i,c in enumerate(p) if c == u][-1] for u in C)
        jlim = min([j for j,c in enumerate(q) if c == u][-1] for u in C)
        lp = 0
        for i in range(ilim+1):
            lp += p[i] in C
            rq = 0
            for j in range(jlim+1):
                rq += q[j] in C
                h = max(O[i][j] if p[i] in C else 0,
                        E[i][j] if q[j] in C else 0)
                if h > lp+rq:
                    return (C,i,j,h,lp+rq) if witness else True
    return None

def templates():
    perms = ["".join(z) for z in permutations(A)]
    ps = [p for p in perms if p[0]=="A" and p.index("B")<p.index("C")]
    pending = [(p,q) for p in ps for q in perms]
    print("first/last permutation pairs up to type automorphisms",len(pending),flush=True)
    for d in (1,2,3,4,6,8):
        def expand(p): return "".join(a*d for a in p)
        pending = [(p,q) for p,q in pending if not stub(expand(p),expand(q),d)]
        print("uniform extreme runs, surviving through d =",d,len(pending),
              "sample",pending[:8],flush=True)

def solve(d,H):
    m = 5*d
    pool = IDPool(start_from=2)
    new = pool.id
    cnf = [[1]]
    def add(*cl):
        if 1 not in cl:
            cnf.append([v for v in cl if v != -1])
    sides = []
    for side in range(2):
        X = [{a:new() for a in A} for i in range(m)]
        for row in X:
            add(*row.values())
            for u,v in combinations(row.values(),2): add(-u,-v)
        prefix = {}
        member = {}
        for C in (*A,*K):
            total = len(C)*d
            member[C] = []
            for row in X:
                if len(C)==1:
                    member[C].append(row[C])
                else:
                    z=new()
                    for a in C: add(-row[a],z)
                    add(-z,*(row[a] for a in C))
                    member[C].append(z)
            p=prefix[C]=[]
            for i in range(m+1):
                lo,hi = max(0,total-(m-i)),min(i,total)
                p.append([1 if r<=lo else -1 if r>hi else new()
                          for r in range(total+2)])
            for i,z in enumerate(member[C]):
                for r in range(1,total+1):
                    h,u,v = p[i+1][r],p[i][r],p[i][r-1]
                    add(-u,h)
                    add(-v,-z,h)
                    add(-h,u,v)
                    add(-h,u,z)
                add(-p[i][total],-z)
        if side==0:
            add(X[0]["A"])
            for i in range(m):
                add(-X[i]["C"],*(X[j]["B"] for j in range(i)))
        sides.append((X,member,prefix))
    X,LM,LP = sides[0]
    Y,RM,RP = sides[1]
    B = {}
    for i in range(m):
        for j in range(m):
            z=B[i,j]=new()
            for a in A:
                add(-X[i][a],z,*(Y[j][c] for c in A if c not in blue[a]))
                add(-X[i][a],-z,*(Y[j][c] for c in A if c in blue[a]))
    prev={}
    for h in range(2,H+1):
        odd = h%2
        cur = {(i,j):new() for i in range((h+1)//2-1,m)
                           for j in range(h//2-1,m)}
        for (i,j),f in cur.items():
            skip = (i,j-1) if odd else (i-1,j)
            pred = (i-1,j) if odd else (i,j-1)
            add(-cur.get(skip,-1),f)
            add(-B[i,j],-(1 if h==2 else prev.get(pred,-1)),f)
            for C in K:
                a,b=C
                guard=(-f,-(LM[C][i] if odd else RM[C][j]),
                       LP[a][i][d],LP[b][i][d],RP[a][j][d],RP[b][j][d])
                for u in range(h):
                    add(*guard, LP[C][i+1][min(2*d+1,u+1)],
                        RP[C][j+1][min(2*d+1,h-u)])
        prev=cur
    print("built extremes-only",d,H,pool.top,len(cnf),flush=True)
    with Solver(name="cadical195",bootstrap_with=cnf) as s:
        del cnf
        tic=monotonic()
        if not s.solve():
            print("UNIFORM EXCLUSION for all t >=",2*d,"stub cap",H,
                  "time",round(monotonic()-tic,2),s.accum_stats(),flush=True)
            return
        model=set(s.get_model())
        def decode(rows):
            return "".join(next(a for a in A if row[a] in model) for row in rows)
        p,q=decode(X),decode(Y)
        assert all(p.count(a)==q.count(a)==d for a in A)
        print("boundary escape, NOT a Ramsey witness",d,H,p,q,
              "unbounded stub check",stub(p,q,d,True),flush=True)

if __name__=="__main__":
    ctx=get_context("fork")
    jobs=[(templates,(),45)] + [(solve,(d,h),sec) for d,h,sec in
                               [(1,6,15),(2,9,30),(3,12,60),(4,12,85),(5,12,100)]]
    live=[]
    end=monotonic()+275
    while (jobs or live) and monotonic()<end:
        while jobs and len(live)<2:
            f,args,sec=jobs.pop(0)
            p=ctx.Process(target=f,args=args)
            p.start()
            live.append((p,args,monotonic()+sec))
        for item in live[:]:
            p,args,deadline=item
            if not p.is_alive():
                p.join()
                if p.exitcode: print("ERROR",args,p.exitcode,flush=True)
                live.remove(item)
            elif monotonic()>=deadline:
                p.terminate()
                p.join()
                print("UNKNOWN",args,flush=True)
                live.remove(item)
        sleep(.1)
    for p,args,_ in live:
        p.terminate()
        p.join()
        print("UNKNOWN batch cutoff",args,flush=True)
```
