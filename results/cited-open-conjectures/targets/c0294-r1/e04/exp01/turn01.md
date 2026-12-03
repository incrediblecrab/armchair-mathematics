```python
from pathlib import Path
import tempfile, subprocess, sys
work = Path(tempfile.mkdtemp(prefix="balanced532-", dir=".")).resolve()
src = r'''
from itertools import combinations, product
from pathlib import Path
import sys, time
from pysat.solvers import Solver

def build(r, d, profile):
    n = 5*r
    edges = [(u,v) for u in range(n) for v in range(u+1,n) if u//r != v//r]
    arc = {}
    for i,(u,v) in enumerate(edges,1):
        arc[u,v],arc[v,u] = i,-i
    nv = len(edges)
    cnf = []
    add = cnf.append
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def lex(x,y):
        prev = []
        diff = [(a,b) for a,b in zip(x,y) if a != b]
        for j,(a,b) in enumerate(diff):
            add(prev+[-b,a])
            if a == -b or j+1 == len(diff): break
            eq = fresh()
            add(prev+[a,b,eq])
            add(prev+[-a,-b,eq])
            prev = [-eq]
    # By reversal and relabeling, 0 attains the global minimum semidegree
    # as its outdegree. Sort its four class counts and put outneighbors first.
    for i,count in enumerate(profile,1):
        for j in range(r):
            a = arc[0,i*r+j]
            add([a if j<count else -a])
    assert sum(profile)==d
    for u in range(n):
        nei = [arc[u,v] for v in range(n) if (u,v) in arc]
        if r==3:
            for group in combinations(nei,4*r-d+1):
                add(list(group))
                add([-a for a in group])
        else:
            from pysat.card import CardEnc
            for sign in [1,-1]:
                f=CardEnc.atleast([sign*a for a in nei],bound=d,top_id=nv)
                cnf.extend(f.clauses)
                nv=f.nv
    # Lex leaders only for permutations which preserve the fixed root bits.
    order = [(i*r+x,j*r+y) for i in range(5) for j in range(i+1,5)
             for y in range(r) for x in range(r)]
    lhs=[arc[e] for e in order]
    def swap(pairs):
        p=list(range(n))
        for a,b in pairs: p[a],p[b]=p[b],p[a]
        lex(lhs,[arc[p[u],p[v]] for u,v in order])
    for i in range(5):
        for a,b in combinations(range(r),2):
            if (i==0 and a==0) or (i and a<profile[i-1]<=b): continue
            swap([(i*r+a,i*r+b)])
    for i,j in combinations(range(1,5),2):
        if profile[i-1]==profile[j-1]:
            swap([(i*r+x,j*r+x) for x in range(r)])
    pre=len(cnf)
    # Split the cycle at its two class-0 vertices. A path between them
    # has 1..7 internal vertices from the other four classes, in any order.
    opts=[[tuple(i*r+x for x in s) for h in range(3)
           for s in combinations(range(r),h)] for i in range(1,5)]
    sets = sorted((tuple(v for block in blocks for v in block)
                   for blocks in product(*opts)),key=lambda s:(len(s),s))
    full=[s for s in sets if len(s)==8]
    sets=[s for s in sets if 1<=len(s)<=7]
    P={}
    for root in range(r):
        dp={}
        for s in sets:
            lasts=[]
            for v in s:
                if len(s)==1:
                    z=arc[root,v]
                else:
                    t=tuple(u for u in s if u!=v)
                    preds=[(dp[t,u],arc[u,v]) for u in t if (t,u) in dp and (u,v) in arc]
                    if not preds: continue
                    z=fresh()
                    for old,e in preds: add([-old,-e,z])
                dp[s,v]=z
                lasts.append((v,z))
            if not lasts: continue
            for b in range(r):
                if b==root: continue
                z=fresh()
                P[root,b,s]=z
                for v,old in lasts: add([-old,-arc[v,b],z])
    joins=0
    for a,b in combinations(range(r),2):
        for s in full:
            for h in range(1,8):
                for t in combinations(s,h):
                    w=tuple(v for v in s if v not in t)
                    f=P.get((a,b,t)); g=P.get((b,a,w))
                    if f and g:
                        add([-f,-g])
                        joins+=1
    return cnf,edges,nv,pre,joins

if __name__=="__main__":
    r=int(sys.argv[1]); profile=tuple(map(int,sys.argv[2]))
    solver=sys.argv[3]; budget=int(sys.argv[4])
    cnf,edges,nv,pre,joins=build(r,sum(profile),profile)
    print("r/profile",r,profile,"orientation/total vars",len(edges),nv,
          "clauses",len(cnf),"pre-DP",pre,"joins",joins,flush=True)
    t=time.monotonic()
    with Solver(name=solver,bootstrap_with=cnf,with_proof=solver=="g4") as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        print("answer",ans,"stats",s.accum_stats(),"seconds",round(time.monotonic()-t,2),flush=True)
        stem=Path(__file__).parent/("r%d-%s"%(r,sys.argv[2]))
        if ans is True:
            pos=set(s.get_model())
            print("edge bits in lex unordered vertex-pair order",
                  "".join(str(int(i in pos)) for i in range(1,len(edges)+1)))
        elif ans is False and solver=="g4":
            proof=s.get_proof()
            with open(str(stem)+".drup","w") as f:
                for line in proof: print(line,file=f)
            with open(str(stem)+".cnf","w") as f:
                print("p cnf",nv,len(cnf),file=f)
                for c in cnf: print(*c,0,file=f)
            print("saved proof lines",len(proof),stem,flush=True)
'''
(work/"search.py").write_text(src)
print("workspace",work,flush=True)
for p in ("3100","1111","3300"):
    try:
        q=subprocess.run([sys.executable,str(work/"search.py"),"3",p,"g4","3500"],
                         capture_output=True,text=True,timeout=62)
        print(q.stdout,q.stderr,flush=True)
    except subprocess.TimeoutExpired as e:
        print(p,"time budget;",e.stdout,flush=True)
```
