```python
from collections import Counter, defaultdict
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Find the smallest induced part of each tested middle that already prevents
# extension. All edges incident to omitted middle vertices can then vary freely.
start = monotonic()
T38 = {1:[36,37],2:[8,9],3:[9],4:[7,8,9,36,37],5:[7,8,9,10,36,37],
       31:[36,38],32:[36,37,38],33:[36,37]}
T39 = {1:[37,38],2:[8,9],3:[9],4:[7,8,9,37,38],5:[7,8,9,10,37,38],
       28:[34],31:[39],32:[37,39],33:[37,38,39],34:[37,38]}
T3 = {1:[7,8,9,10,11],2:[7,37,38],3:[7,8,37,38],4:[10],
      5:[7,8,9,10,37,38],6:[8,9,10,11,37,38],32:[37,39],
      33:[37,38,39],34:[37,38]}
n = 37
E = list(combinations(range(n),2))
def key(T,v):
    return tuple((v[j]-v[i]>=6) ^ (v[j] in T.get(v[i],())) for i,j in E)

seeds = defaultdict(list)
for N,T in [(38,T38),(39,T39)]:
    for S in combinations(range(1,N+1),N-n):
        if N==39 and not (set(S)&set(range(28,35)) and set(S)&{31,32,33,34,35,36,39}):
            continue
        seeds[key(T,[i for i in range(1,N+1) if i not in S])].append((N,S))
champ = key(T3,list(range(2,39)))
order = [champ,*sorted(seeds,key=lambda k:seeds[k][0])]
assert len(seeds)==140

def optimise(k,limit):
    red = {ij for ij,v in zip(E,k) if v}
    blue = set(E)-red
    C = []
    top = n
    memo = {}
    FALSE,TRUE = 0,-1
    def gate(is_or,*args):
        nonlocal top
        stop,skip = (TRUE,FALSE) if is_or else (FALSE,TRUE)
        if stop in args: return stop
        vals = tuple(sorted(set(args)-{skip}))
        if not vals: return skip
        if len(vals)==1: return vals[0]
        tag = (is_or,vals)
        if tag in memo: return memo[tag]
        top+=1
        memo[tag]=top
        # The root is asserted positively. Every asserted gate must produce
        # actual witnesses, but unasserted gates need not report all witnesses.
        if is_or: C.append([-top,*vals])
        else: C.extend([[-top,z] for z in vals])
        return top
    def OR(*args): return gate(True,*args)
    def AND(*args): return gate(False,*args)

    u = list(range(1,n+1))
    A = {(i,j):AND(u[i],u[j]) for i,j in blue}
    for s in range(3,7):
        Q = {}
        for i,j in sorted(blue):
            if j-i<s-1: continue
            if s%2: z = AND(u[i],OR(*(A.get((h,j),0) for h in range(i+1,j))))
            else: z = AND(u[j],OR(*(A.get((i,h),0) for h in range(i+1,j))))
            if z: Q[i,j]=z
        A = Q
        if s==5: D = [OR(*(z for (h,j),z in A.items() if h==i)) for i in range(n)]
        if s==6: F = [OR(*(z for (h,j),z in A.items() if j==i)) for i in range(n)]

    P = {(i,j):AND(u[i],u[j]) for i,j in red}
    for s in range(3,7):
        Q = {}
        for i,j in E:
            if j-i<s-1: continue
            z = AND(u[j],OR(*(P.get((i,h),0) for h in range(i+1,j) if (h,j) in red)))
            if z: Q[i,j]=z
        P = Q
        if s==5: p5 = P
    p6 = P
    def conflict(p,X,Y):
        return OR(*(AND(z,X[i],Y[j]) for (i,j),z in p.items() if X[i] and Y[j]))
    xfail = conflict(p6,F,F)
    bfail = conflict(p6,D,D)
    branches = [bfail]
    # If b is outside the full D, it is outside every restricted D as well;
    # then Y contains the restricted D and the blue-xy obstruction suffices.
    for b in range(n):
        if not D[b]: continue
        Y = [TRUE if i<b else FALSE if i==b else D[i] for i in range(n)]
        branches.append(OR(conflict(p6,Y,Y),conflict(p5,F,Y)))
    root = OR(xfail,AND(*branches))
    assert root>0
    C.append([root])
    with ITotalizer(lits=u,ubound=n-1,top_id=top) as ct:
        C.extend(ct.cnf.clauses)
        cap=ct.rhs[:]
    best = list(range(n))
    lo = 7  # any middle with at most six vertices is not assumed extendible below
    lo = 0
    with Solver(name='g4',bootstrap_with=C) as sl:
        while lo<len(best) and monotonic()<limit:
            q = (lo+len(best)-1)//2
            timer = Timer(max(.01,limit-monotonic()),sl.interrupt)
            timer.start()
            try:
                status=sl.solve_limited(assumptions=[-cap[q]],expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sl.clear_interrupt()
            if status is None: break
            if status is False:
                lo=q+1
            else:
                model=sl.get_model()
                best=[i for i in range(n) if model[i]>0]
                assert len(best)<=q
    return lo,best

def explain(k,S):
    r = dict(zip(E,k))
    F,D,p5,p6 = {},{},{},{}
    for s in (5,6):
        for v in combinations(S,s):
            if all(r[a,b] for a,b in zip(v,v[1:])):
                (p5 if s==5 else p6).setdefault((v[0],v[-1]),v)
            walk = ([v[0],v[4],v[1],v[3],v[2]] if s==5 else
                    [v[5],v[0],v[4],v[1],v[3],v[2]])
            if all(not r[min(a,b),max(a,b)] for a,b in zip(walk,walk[1:])):
                (D if s==5 else F).setdefault(walk[0],walk)
    def obstruction(p,X,Y):
        return next(((i,j,v) for (i,j),v in p.items() if i in X and j in Y),None)
    x=obstruction(p6,F,F)
    out=[]
    def labels(v): return tuple(i+1 for i in v)
    if x:
        i,j,v=x
        return [("all xy/b","x",labels(v),"F walks",labels(F[i]),labels(F[j]))]
    d=obstruction(p6,D,D)
    if not d: return []
    i,j,v=d
    out.append(("blue xy or red with b outside endpoints","y",labels(v),
                "D walks",labels(D[i]),labels(D[j])))
    # Both D endpoints remain forced red to y unless b equals one of them.
    for b in [i,j]:
        Y={t for t in S if t<b or (t>b and t in D)}
        hit=obstruction(p6,Y,Y)
        typ="y"
        if not hit:
            typ="xy"
            hit=obstruction(p5,F,Y)
        if not hit: return []
        a,c,path=hit
        out.append(("red xy, b="+str(b+1),typ,labels(path),
                    "F walks",[labels(F[a])] if typ=="xy" else [],
                    "D walks",[labels(D[t]) for t in ((a,c) if typ=="y" else (c,)) if t>b]))
    return out

hist=Counter()
records=[]
for idx,k in enumerate(order):
    if monotonic()-start>235: break
    lo,S=optimise(k,min(start+242,monotonic()+(35 if idx==0 else 2)))
    cert=explain(k,S)
    assert cert
    source="score-3 middle" if idx==0 else seeds[k][0]
    records.append((len(S),lo,idx,S,cert))
    if idx: hist[lo,len(S)]+=1
    if idx==0 or idx in (1,39):
        print(source,"minimum blocked subset size [lower,upper]",(lo,len(S)),
              "positions in [37]",[t+1 for t in S],"obstructions",cert,flush=True)
print("distinct original seeds processed",len(records)-1,
      "histogram of [lower,upper] on minimum blocking subset size",sorted(hist.items()))
if len(records)>1:
    size,lo,idx,S,cert=min(records[1:])
    print("smallest seed certificate",seeds[order[idx]][0],"positions in [37]",
          [t+1 for t in S],"minimum bounds",(lo,size),"obstructions",cert)
print("seconds",round(monotonic()-start,1))
```
