```python
from itertools import combinations
from math import comb
from time import monotonic
from collections import Counter
import gzip, hashlib, tempfile
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22

# A gap vector lists the counts before q1, between consecutive q's,
# and after q6. An obstruction remains one on increasing any gap.
start = monotonic()
root = Path(tempfile.mkdtemp(prefix="mc7-gaps-", dir="."))
U, S, unknown = [], [], set()

def make(g):
    n = 6+sum(g)
    q = tuple(i+sum(g[:i+1]) for i in range(6))
    Q = set(q)
    c = q[3]
    E = {(i,j):k for k,(i,j) in enumerate(combinations(range(n),2),1)}
    C = []
    blue = set()
    for (i,j),v in E.items():
        if not ((i<c and i not in Q) or (j>c and j not in Q)):
            C.append([-v])
            blue.add(v)

    # Short original AP clauses involving at least four Q vertices.
    short=set()
    out=sorted(set(range(n))-Q)
    for t in (1,2,3):
        for qs in combinations(q,7-t):
            for xs in combinations(out,t):
                a,b,h,d,e,f,z=sorted(qs+xs)
                cl=tuple(sorted({E[a,z],E[b,z],E[b,f],E[h,f],E[h,e],E[d,e]}-blue))
                if len(cl)<=4: short.add(cl)
    C.extend(map(list,sorted(short,key=lambda s:(len(s),s))))

    top=len(E)
    A={}
    for s in range(2,7):
        for w in range(s-1,n):
            for i in range(n-w):
                j=i+w
                top+=1
                u=A[s,i,j]=top
                if w>=s:
                    v=A[s,i+1,j] if s%2==0 else A[s,i,j-1]
                    C.append([-v,u])
                if s==2: C.append([E[i,j],u])
                else:
                    v=A[s-1,i,j-1] if s%2==0 else A[s-1,i+1,j]
                    C.append([E[i,j],-v,u])
    for (i,j),e in E.items():
        if j-i>=6: C.append([e,-A[6,i+1,j]])
    P=E
    for d in (2,3):
        T={}
        for i,j in E:
            if j-i<d: continue
            top+=1
            u=T[i,j]=top
            for h in range(i+d-1,j):
                C.append([-P[i,h],-E[h,j],u])
        P=T
    for (i,j),e in E.items():
        for h in range(i+3,j-2):
            C.append([-P[i,h],-P[h,j],-e])
    return n,q,E,C

def direct(n,red):
    r=[bytearray(n) for _ in range(n)]
    for i,j in red: r[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=bool(r[a][b] and r[b][c] and r[c][d] and r[d][e] and r[e][f] and r[f][g] and r[a][g])
        ap+=not(r[a][g] or r[b][g] or r[b][f] or r[c][f] or r[c][e] or r[d][e])
    return mc,ap

def check(C,proof,tag):
    proof=list(proof)+["0"]
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in proof:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            ok,_=ck.propagate(assumptions=[-x for x in row])
            assert not ok,(tag,len(rows),row)
            rows.append(row)
            if not row: break
            ck.add_clause(row)
    assert rows[-1]==[]
    h=hashlib.sha256()
    for suffix,data in [("cnf",C),("rup",rows)]:
        with gzip.open(root/(tag+"."+suffix+".gz"),"wb",compresslevel=1) as f:
            if suffix=="cnf":
                f.write(f"p cnf {max(abs(x) for cl in C for x in cl)} {len(C)}\n".encode())
            for cl in data:
                raw=(" ".join(map(str,cl+[0]))+"\n").encode()
                f.write(raw)
                if suffix=="rup": h.update(raw)
    return len(rows),h.hexdigest()[:16]

def le(a,b): return all(x<=y for x,y in zip(a,b))
def solve(g,budget,skip=True):
    g=tuple(g)
    if any(le(u,g) for u in U): return "u"
    if any(le(g,s) for s in S): return "s"
    if skip and (g,budget) in unknown: return "?"
    n,q,E,C=make(g)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is None:
            unknown.add((g,budget))
            return "?"
        if not ans:
            tag="g"+"_".join(map(str,g))
            steps,sha=check(C,sol.get_proof(),tag)
            U[:]=[u for u in U if not le(g,u)]+[g]
            print("RUP",g,"steps",steps,sha,flush=True)
            return "U"
        pos={x for x in sol.get_model() if x>0}
    red=sorted(ij for ij,e in E.items() if e in pos)
    assert all((i<q[3] and i not in q) or (j>q[3] and j not in q) for i,j in red)
    counts=direct(n,red)
    assert counts==(0,0)
    S[:]=[s for s in S if not le(s,g)]+[g]
    if n==39:
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"red",[(i+1,j+1) for i,j in red],
              "subsets",comb(n,7),"MC7,AP7",counts,flush=True)
        raise SystemExit
    return "S"

# Exact obstruction frontier for the two gaps immediately beside q4,
# followed by adjacent pairs one gap farther out. Every trimmed model
# has all six Q and every unspecified edge is free.
for i,j,amax,bmax in [(3,4,7,10),(2,3,18,6),(4,5,9,21)]:
    last=bmax+1
    for a in range(amax+1):
        if monotonic()-start>160: break
        lo,hi=-1,last
        while hi-lo>1:
            b=(lo+hi)//2
            g=[0]*7; g[i]=a; g[j]=b
            status=solve(g,14000)
            if status in "Uu": hi=b
            elif status in "Ss": lo=b
            else: break
        print("pair",i,j,"a",a,"sat through",lo,
              "unsat from",hi if hi<=bmax else None,flush=True)
        last=hi

# Sample actual 39-vertex placements, freeing every colour compatible
# with the specified cover. Shrink refuted placements to reusable cores.
import random
rng=random.Random(741)
stats=Counter()
for trial in range(48):
    if monotonic()-start>242: break
    q=sorted(rng.sample(range(39),6))
    g=tuple(y-x-1 for x,y in zip([-1]+q,q+[39]))
    s=solve(g,30000)
    stats[s]+=1
    if s!="U": continue
    h=list(g)
    order=list(range(7)); rng.shuffle(order)
    for i in order:
        if monotonic()-start>242: break
        lo,hi=-1,h[i]
        while hi-lo>1 and monotonic()-start<242:
            m=(lo+hi)//2
            trialg=h.copy();trialg[i]=m
            ans=solve(trialg,3500)
            if ans in "Uu": hi=m
            else: lo=m
        h[i]=hi
print("39-vertex sampled",dict(stats),"minimal checked gap obstructions",U,flush=True)

# Count all placements excluded by the checked obstruction antichain.
# At each coordinate discard obstructions already too large to fit.
from functools import lru_cache
@lru_cache(None)
def survive(t,left,us):
    if not us: return comb(left+6-t,6-t)
    if any(not any(u[t:]) for u in us): return 0
    if t==6: return int(not any(u[6]<=left for u in us))
    return sum(survive(t+1,left-v,tuple(u for u in us if u[t]<=v))
               for v in range(left+1))
left=survive(0,33,tuple(sorted(U)))
print("all placements",comb(39,6),"certifiably excluded",comb(39,6)-left,
      "not excluded",left,"runtime",round(monotonic()-start,1),flush=True)
```
