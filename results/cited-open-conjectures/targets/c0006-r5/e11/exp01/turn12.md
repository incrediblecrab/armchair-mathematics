```python
from itertools import combinations, product
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, hashlib, gzip, json
from pysat.solvers import Glucose4, Minisat22

# Jointly test exact q4 splits containing seven consecutive blue cliques.
# Every 39-vertex placement of this kind has a size-six block, usable as Q.
# A red MC7 must use exactly one vertex per block. Thus we can set every
# edge between nonconsecutive blocks, except block 1 to 7, red WLOG.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-blockcert-",dir="."))
def make(shape):
    n=sum(shape)
    block=[h for h,t in enumerate(shape) for _ in range(t)]
    B=[[i for i in range(n) if block[i]==h] for h in range(7)]
    pairs=list(combinations(range(n),2))
    E={ij:k+1 for k,ij in enumerate(pairs)}
    C=[]; fixed={}
    for (i,j),v in E.items():
        d=block[j]-block[i]
        if d not in (1,6):
            fixed[v]=bool(d)
            C.append([v if d else -v])
    # Original AP7 clauses for every seven-subset of either endpoint block
    # pair; include the wrap pair, whose vertex order is block 1 then 7.
    local=set()
    for h,k in [(i,i+1) for i in range(6)]+[(0,6)]:
        for a,b,c,d,e,f,g in combinations(B[h]+B[k],7):
            row=(E[a,g],E[b,g],E[b,f],E[c,f],E[c,e],E[d,e])
            local.add(tuple(sorted(v for v in row if v not in fixed)))
    for row in sorted(local,key=lambda r:(len(r),r)):
        C.append(list(row))
        if len(row)==1: fixed[row[0]]=True

    # Full AP avoidance, including copies using three or more blocks.
    top=len(E); A={}
    for s in range(2,7):
        for d in range(s-1,n):
            for i in range(n-d):
                j=i+d; e=E[i,j]
                prev=A.get((s,i+1,j) if not s%2 else (s,i,j-1))
                sub=A.get((s-1,i,j-1) if not s%2 else (s-1,i+1,j))
                if fixed.get(e) is True or (s>2 and sub is None):
                    if prev is not None: A[s,i,j]=prev
                    continue
                if s==2 and prev is None:
                    A[s,i,j]=-e
                    continue
                top+=1; u=A[s,i,j]=top
                if prev is not None: C.append([-prev,u])
                C.append([e,u] if s==2 else [e,-sub,u])
    for (i,j),e in E.items():
        u=A.get((6,i+1,j))
        if u is not None: C.append([e,-u])

    # Exact red transversals through consecutive blocks. Split at block 4
    # and propagate both halves to exploit the at-most-six source vertices.
    F={(i,j):E[i,j] for i in B[0] for j in B[1]}
    for k in (2,3):
        D={}
        for i in B[0]:
            for j in B[k]:
                top+=1; D[i,j]=top
                for h in B[k-1]: C.append([-F[i,h],-E[h,j],top])
        F=D
    G={(i,j):E[i,j] for i in B[5] for j in B[6]}
    for k in (4,3):
        D={}
        for i in B[k]:
            for j in B[6]:
                top+=1; D[i,j]=top
                for h in B[k+1]: C.append([-E[i,h],-G[h,j],top])
        G=D
    for i,h,j in product(B[0],B[3],B[6]):
        C.append([-F[i,h],-G[h,j],-E[i,j]])
    return B,E,C,top

def counts(n,red):
    R=[bytearray(n) for _ in range(n)]
    for i,j in red: R[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=bool(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[e][f] and R[f][g] and R[a][g])
        ap+=not(R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e])
    return mc,ap

def certificate(C,nv,proof,shape):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split()))
            assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(shape,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    name="".join(map(str,shape)); h=hashlib.sha256()
    for ext,ls,head in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(name+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(data)
        h.update(data)
    return len(rows),h.hexdigest()[:16]

U={}; S=[]; tested=set(); largest=[0,None]
def le(s,t): return all(x<=y for x,y in zip(s,t))
def test(shape,budget):
    shape=tuple(shape)
    if any(le(u,shape) for u in U): return "u"
    if any(le(shape,s) for s in S): return "s"
    if (shape,budget) in tested: return "?"
    tested.add((shape,budget))
    B,E,C,nv=make(shape)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is None: return "?"
        if not ans:
            cert=certificate(C,nv,sol.get_proof(),shape)
            for u in [u for u in U if le(shape,u)]: del U[u]
            U[shape]=cert
            return "U"
        yes={v for v in sol.get_model() if v>0}
    n=sum(shape)
    red={ij for ij,e in E.items() if e in yes}
    assert all(ij not in red for b in B for ij in combinations(b,2))
    # Count by independent exact DP for trimmed models.
    P={ij:int(ij in red) for ij in E}
    L=R={ij:int(ij not in red) for ij in E}
    for _ in range(5):
        P={(i,j):sum(P[i,h] for h in range(i+1,j) if (h,j) in red) for i,j in E}
        L,R=({(i,j):sum(R[h,j] for h in range(i+1,j)) if (i,j) not in red else 0 for i,j in E},
             {(i,j):sum(L[i,h] for h in range(i+1,j)) if (i,j) not in red else 0 for i,j in E})
    assert sum(P[ij] for ij in red)==sum(L.values())==0
    S[:]=[s for s in S if not le(s,shape)]+[shape]
    if n>largest[0]: largest[:]=[n,shape]
    if n==39:
        q=next(b for b in B if len(b)==6)
        assert all((i<q[3] and i not in q) or (j>q[3] and j not in q) for i,j in red)
        exact=counts(n,red)
        assert exact==(0,0)
        print("COUNTEREXAMPLE",json.dumps(dict(Q=[v+1 for v in q],
              red=sorted((i+1,j+1) for i,j in red),subsets=comb(n,7),counts=exact)),flush=True)
        raise SystemExit
    return "S"

def deficits(d,k):
    if k==1:
        if d<=5: yield (6-d,)
    else:
        for i in range(min(5,d)+1):
            for v in deficits(d-i,k-1): yield (6-i,)+v

from collections import Counter
import random
rng=random.Random(7413)
targets=list(deficits(3,7)); assert len(targets)==84
rng.shuffle(targets)
for budget in (8000,60000,240000):
    result=Counter()
    for shape in targets:
        if monotonic()-start>180: break
        res=test(shape,budget); result[res]+=1
        if res!="U": continue
        # A checked trimmed obstruction excludes any coordinatewise
        # extension, so a small proof can cover many q4 placements.
        h=list(shape)
        for k in rng.sample(range(7),7):
            if monotonic()-start>160: break
            lo,hi=0,h[k]
            while hi-lo>1:
                mid=(lo+hi)//2
                v=tuple(h[:k]+[mid]+h[k+1:])
                if test(v,2400) in ("u","U"): hi=mid
                else: lo=mid
            h[k]=hi
    remaining=[t for t in targets if not any(le(u,t) for u in U)]
    print("39 vertices budget",budget,"results",dict(result),"unresolved",remaining,flush=True)
    if not remaining or monotonic()-start>180: break

# Measure sharpness *within the same seven-block search*: at 38 vertices
# a SAT result is evidence of a boundary, not a counterexample.
short=list(deficits(4,7)); rng.shuffle(short)
hist=Counter()
for shape in short:
    if monotonic()-start>244: break
    hist[test(shape,20000)]+=1
print("38 vertices",len(short),"shapes; results",dict(hist),"largest verified",largest,
      "39 shapes excluded",sum(any(le(u,t) for u in U) for t in targets),"/",len(targets),
      "RUP antichain",sorted(U.items()),"seconds",round(monotonic()-start,1),flush=True)
```
