```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, gzip, hashlib
from pysat.solvers import Glucose4, Minisat22

start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-seed-",dir="."))
def seed(n):
    r={(i,j) for i,j in combinations(range(1,n+1),2) if j-i>=6}
    z=n-38
    for i,js in [(1,[36+z,37+z]),(2,[8,9]),(3,[9]),
                 (4,[7,8,9,36+z,37+z]),(5,[7,8,9,10,36+z,37+z]),
                 (31+z,[36+z,38+z]),(32+z,[36+z,37+z,38+z]),
                 (33+z,[36+z,37+z])]:
        for j in js: r.symmetric_difference_update([(i,j)])
    return r

def pat(n,red):
    E=list(combinations(range(1,n+1),2))
    P={ij:int(ij in red) for ij in E}
    for t in range(2,7):
        P={(i,j):sum(P[i,h] for h in range(i+1,j) if (h,j) in red) for i,j in E}
    mc=sum(P[ij] for ij in red)
    L=R={ij:int(ij not in red) for ij in E}
    for t in range(3,8):
        L,R=({(i,j):sum(R[h,j] for h in range(i+1,j)) if (i,j) not in red else 0 for i,j in E},
             {(i,j):sum(L[i,h] for h in range(i+1,j)) if (i,j) not in red else 0 for i,j in E})
    return mc,sum(L.values())

def cliques(n,red):
    V=range(1,n+1)
    right={i:{j for j in range(i+1,n+1) if (i,j) not in red} for i in V}
    def gen(s,T):
        if len(s)==6: yield tuple(s); return
        if len(s)+len(T)<6: return
        for i in sorted(T):
            yield from gen(s+[i],T&right[i])
    return list(gen([],set(V)))

def violates(q,i,j):
    return not ((i<q[3] and i not in q) or (j>q[3] and j not in q))

for n in [38,39]:
    r=seed(n); qs=cliques(n,r)
    hist=Counter(sum(violates(q,i,j) for i,j in r) for q in qs)
    good=[q for q in qs if not any(violates(q,i,j) for i,j in r)]
    print("seed",n,"edges",len(r),"MC7/AP7",pat(n,r),"blue K6",len(qs),
          "cover-violation histogram",sorted(hist.items()),"compatible Q",good,flush=True)

n=39; V=range(1,n+1); r=seed(n)
E={ij:k for k,ij in enumerate(combinations(V,2),1)}
C=[]; top=len(E); A={}
for s in range(2,7):
    for w in range(s-1,n):
        for i in range(1,n-w+1):
            j=i+w; top+=1; u=A[s,i,j]=top
            if w>=s:
                v=A[s,i+1,j] if not s%2 else A[s,i,j-1]
                C.append([-v,u])
            if s==2: C.append([E[i,j],u])
            else:
                v=A[s-1,i,j-1] if not s%2 else A[s-1,i+1,j]
                C.append([E[i,j],-v,u])
for (i,j),e in E.items():
    if j-i>=6: C.append([e,-A[6,i+1,j]])
P=E
for t in (2,3):
    T={}
    for i,j in E:
        if j-i<t: continue
        top+=1; u=T[i,j]=top
        for h in range(i+t-1,j): C.append([-P[i,h],-E[h,j],u])
    P=T
for (i,j),e in E.items():
    for h in range(i+3,j-2): C.append([-P[i,h],-P[h,j],-e])

def extra(q):
    blue={e for (i,j),e in E.items() if violates(q,i,j)}
    H=[[-e] for e in sorted(blue)]
    low=set(); out=sorted(set(V)-set(q))
    for k in (1,2,3):
        for qs in combinations(q,7-k):
            for xs in combinations(out,k):
                a,b,c,d,e,f,g=sorted(qs+xs)
                t=tuple(sorted({E[a,g],E[b,g],E[b,f],E[c,f],E[c,e],E[d,e]}-blue))
                if len(t)<=4: low.add(t)
    return H+[list(t) for t in sorted(low,key=lambda t:(len(t),t))]

def direct(red):
    R=[bytearray(40) for i in range(40)]
    for i,j in red: R[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(V,7):
        mc+=bool(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g])
        ap+=not(R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e])
    return mc,ap

def certificate(F,proof,q):
    tag="q"+"_".join(map(str,q)); rows=[]
    with Minisat22(bootstrap_with=F) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            ok,_=ck.propagate(assumptions=[-x for x in row])
            assert not ok,(q,len(rows),row)
            rows.append(row)
            if not row: break
            ck.add_clause(row)
    assert rows[-1]==[]
    for ext,ls in [("cnf",F),("rup",rows)]:
        with gzip.open(root/(tag+"."+ext+".gz"),"wt",compresslevel=1) as f:
            if ext=="cnf": f.write(f"p cnf {top} {len(F)}\n")
            for cl in ls: f.write(" ".join(map(str,cl+[0]))+"\n")
    return len(rows)

# Prefer precisely the clique positions compatible with the near-witness.
# Repair probes freeze only colours far from either end. Their UNSAT cores
# are reused solely as implied clauses; the final probe has NO assumptions.
order=sorted(good,key=lambda q:(q[-1]-q[0]==5,abs(q[3]-20),q))
baseph=[e if ij in r else -e for ij,e in E.items()]
for q in order:
    if monotonic()-start>243: break
    F=C+extra(q)
    status=[]
    with Glucose4(bootstrap_with=F) as sol:
        sol.set_phases(baseph)
        for radius,budget in [(7,4000),(11,6000),(15,8000),(20,28000)]:
            frozen=[baseph[e-1] for (i,j),e in E.items()
                    if min(i,40-i)>radius and min(j,40-j)>radius] if radius<20 else []
            sol.conf_budget(budget)
            ans=sol.solve_limited(assumptions=frozen)
            if ans is True:
                pos={v for v in sol.get_model() if v>0}
                red=sorted(ij for ij,e in E.items() if e in pos)
                assert not any(violates(q,i,j) for i,j in red)
                counts=direct(red)
                assert counts==(0,0)
                print("COUNTEREXAMPLE Q",q,"RED",red,"subsets",comb(39,7),"counts",counts,flush=True)
                raise SystemExit
            if ans is False:
                core=sol.get_core() or []
                if core:
                    sol.add_clause([-x for x in core])
                    status.append(("local-UNSAT",len(frozen),len(core)))
                else:
                    status.append("full-UNSAT")
                    with Glucose4(bootstrap_with=F,with_proof=True) as rep:
                        rep.conf_budget(180000)
                        if rep.solve_limited() is False:
                            print("RUP full Q",q,"steps",certificate(F,rep.get_proof(),q),flush=True)
                    break
            else: status.append(("unknown",len(frozen)))
    print("placement",q,"q4",q[3],status,flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
