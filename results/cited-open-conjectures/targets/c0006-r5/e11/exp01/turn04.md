```python
from itertools import combinations
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, gzip, hashlib, json
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
root = Path(tempfile.mkdtemp(prefix="mc7-cut-", dir="."))
U, S, records = [], [], []

def instance(lengths, b):
    # Retain all six omitted vertices and the specified disjoint red paths.
    n = 6 + sum(t-1 for t in lengths)
    c = 3+b                         # zero-based q4
    V = range(n)
    p = IDPool()
    C = []
    E = {(i,j):p.id() for i,j in combinations(V,2)}
    Q = [p.id() for i in V]
    def eq(xs,k):
        if k==0: C.extend([-x] for x in xs)
        elif k==len(xs): C.extend([x] for x in xs)
        else:
            C.extend(CardEnc.equals(xs,bound=k,vpool=p,
                                    encoding=EncType.seqcounter).clauses)
    eq(Q[:c],3)
    C.append([Q[c]])
    eq(Q[c+1:],2)
    for (i,j),e in E.items():
        C.append([-e,-Q[i]] if j<=c else
                 [-e,-Q[j]] if i>=c else [-e,-Q[i],-Q[j]])

    A = {}
    for s in range(2,7):
        # Increasing width is essential: slack propagation uses width d-1.
        for d in range(s-1,n):
            for i in range(n-d):
                j=i+d
                u=A[s,i,j]=p.id()
                if d>=s:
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
            u=T[i,j]=p.id()
            for h in range(i+d-1,j):
                C.append([-P[i,h],-E[h,j],u])
        P=T
    for (i,j),e in E.items():
        for h in range(i+3,j-2):
            C.append([-e,-P[i,h],-P[h,j]])

    X=[[p.id() for i in V] for t in lengths]
    for i in V:
        xs=[x[i] for x in X]
        C.append([Q[i]]+xs)
        C.extend([-u,-v] for u,v in combinations(xs,2))
    for k,(x,t) in enumerate(zip(X,lengths)):
        both=[p.id() for i in V]
        for i,u in enumerate(both):
            C.extend([[-u,x[i]],[-u,Q[i]],[-x[i],-Q[i],u]])
        eq(both,1)
        if k+1<len(X): eq(x,t)
        for (i,j),e in E.items():
            C.append([-x[i],-x[j],e]+x[i+1:j])
    return n,c,C,E,Q,X

def direct(n,red):
    R=[bytearray(n) for _ in range(n)]
    for i,j in red: R[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=bool(R[a][b] and R[b][c] and R[c][d] and R[d][e] and
                 R[e][f] and R[f][g] and R[a][g])
        ap+=not(R[a][g] or R[b][g] or R[b][f] or R[c][f] or R[c][e] or R[d][e])
    return mc,ap

def certificate(C,proof,tag):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            ok,_=ck.propagate(assumptions=[-lit for lit in row])
            if ok: raise RuntimeError(("not RUP",tag,len(rows),row))
            rows.append(row)
            if not row: break
            ck.add_clause(row)
    assert rows[-1]==[]
    nv=max(abs(x) for cl in C for x in cl)
    h=hashlib.sha256()
    for ext,ls,header in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        with gzip.open(root/(tag+"."+ext+".gz"),"wb",compresslevel=1) as out:
            data=header.encode()
            out.write(data); h.update(data)
            for cl in ls:
                data=(" ".join(map(str,cl+[0]))+"\n").encode()
                out.write(data); h.update(data)
    return len(rows),h.hexdigest()[:20]

def solve(lengths,b,budget):
    n,c,C,E,Q,X=instance(lengths,b)
    tag="p"+"-".join(map(str,lengths))+"_b"+str(b)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is None: return "?"
        if not ans:
            size,sha=certificate(C,sol.get_proof(),tag)
            records.append((tag,size,sha))
            print("RUP",tag,size,sha,flush=True)
            return "U"
        pos={x for x in sol.get_model() if x>0}
    red={ij for ij,e in E.items() if e in pos}
    q=[i for i in range(n) if Q[i] in pos]
    assert len(q)==6 and q[3]==c
    assert all((i<c and i not in q) or (j>c and j not in q) for i,j in red)
    for t,x in zip(lengths,X):
        path=[i for i,u in enumerate(x) if u in pos]
        assert len(path)==t and len(set(path)&set(q))==1
        assert all(ij in red for ij in zip(path,path[1:]))
    mc,ap=direct(n,red)
    assert (mc,ap)==(0,0)
    if n==39:
        print("COUNTEREXAMPLE",json.dumps(dict(Q=[v+1 for v in q],
              red=sorted((i+1,j+1) for i,j in red),counts=[comb(n,7),mc,ap])),flush=True)
    return "S"

def single(b,a):
    if any(x<=b and y<=a for x,y in U): return "u"
    if any(x>=b and y>=a for x,y in S): return "s"
    status=solve((b+a+1,),b,35000)
    if status=="U": U.append((b,a))
    if status=="S": S.append((b,a))
    return status

print("S=directly verified, U=RUP, lowercase=by trimming; ?=UNKNOWN",flush=True)
for total in [9,12,7,10,8,11,13,14,15]:
    if monotonic()-start>175: break
    row=[]
    for b in range(total+1):
        if monotonic()-start>190: break
        row.append(single(b,total-b))
    print("b+a",total,"increasing b","".join(row),flush=True)
print("minimal single-path obstructions",
      sorted((x,y) for x,y in U if not any((u,v)!=(x,y) and u<=x and v<=y for u,v in U)),
      flush=True)
for lengths in [(8,8),(9,7),(10,6),(8,7),(7,7)]:
    total=sum(lengths)-2
    for b in dict.fromkeys([0,total,total//2,1,total-1,total//2-1,total//2+1]):
        if monotonic()-start>258: break
        ans=solve(lengths,b,24000)
        print("two paths",lengths,"before/after",(b,total-b),ans,flush=True)
    if monotonic()-start>258: break
print("checked proofs",len(records),"elapsed",round(monotonic()-start,1),flush=True)
```
