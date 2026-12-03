```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc7_ap5_n26_", dir=".")).resolve()
print("ARTIFACT DIRECTORY", work, flush=True)
src = r'''
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import gzip
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N = 26
V = range(N)
pairs = list(combinations(V, 2))

def build(anchor=None, cycles=True):
    pool = IDPool()
    var = pool.id
    F = []
    E = {(a,b): var(("B",a,b)) for a,b in pairs}
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    def at_least(xs,k):
        F.extend(CardEnc.atleast(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def at_most(xs,k):
        F.extend(CardEnc.atmost(xs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)

    # T[b,j] means p_b <= j. A blue predecessor pair a<b in column j
    # requires p_a <= j and p_b >= j, including equality in both.
    T = {(b,j):var(("T",b,j)) for b in V for j in range(b,N)}
    for b in V:
        F.append([T[b,N-1]])
        for j in range(b,N-1):
            F.append([-T[b,j],T[b,j+1]])
    for a,b,j in combinations(V,3):
        F.append([-E[a,j],-E[b,j],T[a,j]])
        F.append([-E[a,j],-E[b,j],-T[b,j-1]])

    for i in V:
        xs = [edge(i,j) for j in V if i!=j]
        at_least(xs,6 if anchor is not None and i<anchor else 5)
        if i==anchor:
            at_most(xs,5)

    if cycles:
        # P_h(a,b) is forced true by every increasing red h-edge path.
        # Two three-edge paths meeting at m force the closing edge blue.
        P = {(h,a,b):var(("P",h,a,b)) for h in (2,3) for a,b in pairs if b-a>=h}
        for a,m,b in combinations(V,3):
            F.append([E[a,m],E[m,b],P[2,a,b]])
            if m-a>=2:
                F.append([-P[2,a,m],E[m,b],P[3,a,b]])
            if b-m>=2:
                F.append([E[a,m],-P[2,m,b],P[3,a,b]])
            if min(m-a,b-m)>=3:
                F.append([-P[3,a,m],-P[3,m,b],E[a,b]])

    if anchor is not None:
        order = [(anchor+d)%N for d in range(1,N)]
        C = {(i,r):var(("rank",i,r)) for i in order for r in range(5)}
        for i in order:
            roles = [edge(anchor,i)]+[C[i,r] for r in range(5)]
            F.append(roles)
            for x,y in combinations(roles,2):
                F.append([-x,-y])
        for i,j in combinations(order,2):
            for r in range(5):
                for s in range(r+1):
                    F.append([-C[i,r],-C[j,s],edge(i,j)])

        # H[t,r,k]: >= k occurrences of rank r in the first t positions.
        # Each rank has exactly four. Each prefix has at least as many
        # r's as (r+1)'s: otherwise no forward perfect red matching
        # between these two blue 4-cliques (Konig and no blue K5).
        H = {(t,r,k):var(("H",t,r,k)) for t in range(N)
             for r in range(5) for k in range(1,5)}
        for r in range(5):
            for k in range(1,5):
                F.append([-H[0,r,k]])
                F.append([H[N-1,r,k]])
            for t,i in enumerate(order,1):
                x = C[i,r]
                F.append([-H[t-1,r,4],-x])
                for k in range(1,5):
                    a,y = H[t-1,r,k],H[t,r,k]
                    F.append([-a,y])
                    F.append([-y,a,x])
                    if k==1:
                        F.append([-x,y])
                    else:
                        z=H[t-1,r,k-1]
                        F.append([-x,-z,y])
                        F.append([-y,a,z])
                    if r:
                        F.append([-y,H[t,r-1,k]])
    return F,E,pool.top

def enumerate_model(model,E):
    pos=set(l for l in model if l>0)
    B=[[False]*N for _ in V]
    for (a,b),l in E.items():
        B[a][b]=B[b][a]=l in pos
    red=blue=n7=n5=0
    for a,b,c,d,e,f,g in combinations(V,7):
        n7+=1
        red+=not (B[a][b] or B[b][c] or B[c][d] or B[d][e] or
                  B[e][f] or B[f][g] or B[a][g])
    for a,b,c,d,e in combinations(V,5):
        n5+=1
        blue+=B[a][e] and B[b][e] and B[b][d] and B[c][d]
    rows=[format(sum(int(B[a][b])<<(b-a-1) for b in range(a+1,N)),"x") for a in V]
    assert (n7,n5)==(657800,65780)
    return red,blue,n7,n5,rows

def retain_checked(F,nvar,proof,where,label):
    # Check each addition by unit propagation in a different solver.
    # Ignoring deletions is sound for RUP. Never certify a non-RUP step.
    raw=("\n".join(proof)+"\n").encode()
    cnf=(f"p cnf {nvar} {len(F)}\n"+"".join(
        " ".join(map(str,c))+" 0\n" for c in F)).encode()
    for ext,data in [("cnf",cnf),("drat",raw)]:
        with gzip.open(where/(label+"."+ext+".gz"),"wb") as w:
            w.write(data)
    additions=0
    with Solver(name="m22") as ck:
        conflict=False
        for c in F:
            if not ck.add_clause(c,no_return=False):
                conflict=True
                break
        for line in proof:
            if conflict: break
            if line.startswith("d "): continue
            ls=list(map(int,line.split()))
            assert ls and ls[-1]==0
            c=ls[:-1]
            ok,_=ck.propagate(assumptions=[-l for l in c])
            if ok:
                return False,additions,sha256(raw).hexdigest()
            additions+=1
            if not c or not ck.add_clause(c,no_return=False):
                conflict=True
        if not conflict:
            conflict=not ck.propagate()[0]
    return conflict,additions,sha256(raw).hexdigest()

def probe(where,anchor,cycles,budget):
    from time import monotonic
    start=monotonic()
    label="degree_relaxation" if not cycles else f"first_{anchor+1:02d}"
    F,E,nvar=build(anchor,cycles)
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as s:
        s.conf_budget(budget)
        result=s.solve_limited()
        stats=s.accum_stats()
        print(label,"vars",nvar,"clauses",len(F),"result",result,
              "conflicts",stats["conflicts"],"seconds",round(monotonic()-start,2),flush=True)
        if result is False:
            checked=retain_checked(F,nvar,s.get_proof() or [],where,label)
            print(label,"RUP_CHECK",checked,flush=True)
            return "checked-unsat" if checked[0] else "unchecked"
        if result is True:
            cert=enumerate_model(s.get_model(),E)
            print(label,"(red MC7,blue AP5,7-sets,5-sets)",cert[:4],flush=True)
            assert cert[1]==0
            if cycles:
                assert cert[0]==0
            print(label,"BLUE hex rows (bit j-i-1):"," ".join(cert[4]),flush=True)
            (where/(label+".blue.txt")).write_text(" ".join(cert[4])+"\n")
            return "witness" if cert[0]==0 else "relaxation-only"
        return "unknown"
'''
(work/"search.py").write_text(src)
ns = {}
exec(compile(src,str(work/"search.py"),"exec"),ns)

# Check the threshold characterization against the paper's definition on
# all colourings of six vertices, including cases with overlapping copies.
from itertools import combinations
p = list(combinations(range(6),2))
quints = list(combinations(range(6),5))
free = 0
for mask in range(1<<len(p)):
    B = {edge for h,edge in enumerate(p) if mask>>h&1}
    direct = not any(all(x in B for x in ((a,e),(b,e),(b,d),(c,d)))
                     for a,b,c,d,e in quints)
    lo,hi = [0]*6,[5]*6
    for j in range(6):
        pred = [i for i in range(j) if (i,j) in B]
        for b in pred[1:]: lo[b] = max(lo[b],j)
        for b in pred[:-1]: hi[b] = min(hi[b],j)
    assert direct == all(x<=y for x,y in zip(lo,hi))
    free += direct
print("threshold equivalence: 32768 colourings;",free,"AP5-free",flush=True)

from time import monotonic
start = monotonic()
rel = ns["probe"](work,None,False,5000)
if rel not in ("checked-unsat","witness"):
    results={}
    for a in [14,0,13,1,12,2,11,3,10,4,9,5,8,6,7]:
        if monotonic()-start>245: break
        results[a+1]=ns["probe"](work,a,True,6000)
        if results[a+1]=="witness": break
    print("26-vertex branch results (one-based):",sorted(results.items()),flush=True)
```
