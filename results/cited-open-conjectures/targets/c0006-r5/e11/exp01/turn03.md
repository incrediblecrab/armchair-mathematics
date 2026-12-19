```python
from itertools import combinations
from pathlib import Path
from math import comb
from time import monotonic
import gzip, hashlib, tempfile
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Self-contained: the preceding run's files did not persist.
root = Path(tempfile.mkdtemp(prefix="mc7-cert-", dir="."))
start = monotonic()

def instance(lengths, b):
    # Keep all six Q vertices and one or two matched paths trimmed at
    # their ends. "lengths" counts vertices, including one Q per path.
    n = 6 + sum(t-1 for t in lengths)
    c = 4 + b
    V = range(n)
    p = IDPool()
    fresh = p.id
    C = []
    E = {(i,j):fresh() for i,j in combinations(V,2)}
    Q = [fresh() for i in V]
    def exactly(xs,k):
        if k == 0: C.extend([[-x] for x in xs])
        elif k == len(xs): C.extend([[x] for x in xs])
        else: C.extend(CardEnc.equals(xs,bound=k,vpool=p,
                                      encoding=EncType.seqcounter).clauses)
    exactly(Q[:c-1],3)
    C.append([Q[c-1]])
    exactly(Q[c:],2)
    for (i,j),e in E.items():
        C.append([-e,-Q[i]] if j<c else
                 [-e,-Q[j]] if i>=c-1 else [-e,-Q[i],-Q[j]])

    # Blue inward alternating path, with slack at the unfixed endpoint.
    A = {}
    for s in range(2,7):
        for (i,j),e in E.items():
            if j-i<s-1: continue
            u = A[s,i,j] = fresh()
            if j-i>=s:
                v = A[s,i+1,j] if s%2==0 else A[s,i,j-1]
                C.append([-v,u])
            if s==2: C.append([e,u])
            else:
                v = A[s-1,i,j-1] if s%2==0 else A[s-1,i+1,j]
                C.append([e,-v,u])
    for (i,j),e in E.items():
        if j-i>=6: C.append([e,-A[6,i+1,j]])

    # Exact-length increasing red paths, joined at the fourth vertex.
    P = E
    for d in (2,3):
        T = {}
        for i,j in E:
            if j-i<d: continue
            u = T[i,j] = fresh()
            for h in range(i+d-1,j):
                C.append([-P[i,h],-E[h,j],u])
        P = T
    for (i,j),e in E.items():
        for h in range(i+3,j-2):
            C.append([-e,-P[i,h],-P[h,j]])

    paths = [[fresh() for i in V] for t in lengths]
    for i in V:
        xs = [x[i] for x in paths]
        C.append([Q[i]]+xs)
        for u,v in combinations(xs,2): C.append([-u,-v])
    for s,(X,t) in enumerate(zip(paths,lengths)):
        both = [fresh() for i in V]
        for i,u in enumerate(both):
            C.extend([[-u,X[i]],[-u,Q[i]],[-X[i],-Q[i],u]])
        exactly(both,1)
        if s+1<len(lengths): exactly(X,t)
        for (i,j),e in E.items():
            C.append([-X[i],-X[j],e]+X[i+1:j])
    return n,c,C,E,Q,paths

def verify_model(n,c,E,Q,paths,lengths,model):
    yes = set(x for x in model if x>0)
    red = {ij for ij,e in E.items() if e in yes}
    qq = [i for i in range(n) if Q[i] in yes]
    assert len(qq)==6 and qq[3]==c-1
    assert all((i<c-1 and i not in qq) or (j>c-1 and j not in qq)
               for i,j in red)
    for X,t in zip(paths,lengths):
        v = [i for i,x in enumerate(X) if x in yes]
        assert len(v)==t and len(set(v)&set(qq))==1
        assert all(ij in red for ij in zip(v,v[1:]))
    r = [bytearray(n) for _ in range(n)]
    for i,j in red: r[i][j]=1
    mc=ap=0
    for a,b,d,e,f,g,h in combinations(range(n),7):
        mc += bool(r[a][b] and r[b][d] and r[d][e] and r[e][f] and
                   r[f][g] and r[g][h] and r[a][h])
        ap += not (r[a][h] or r[b][h] or r[b][g] or r[d][g] or
                   r[d][f] or r[e][f])
    assert (mc,ap)==(0,0)
    if n==39:
        print("COUNTEREXAMPLE Q", [i+1 for i in qq], "RED",
              sorted((i+1,j+1) for i,j in red),"counts",comb(n,7),mc,ap,flush=True)

def checked(C,proof,tag):
    # Ignore deletion steps; a unit contradiction remains one on adding clauses.
    rows = [list(map(int,s.split())) for s in proof if s and not s.startswith("d")]
    if not rows or rows[-1]!=[0]: rows.append([0])
    with Minisat22(bootstrap_with=C) as ck:
        for i,row in enumerate(rows):
            assert row[-1]==0
            ok,_=ck.propagate(assumptions=[-x for x in row[:-1]])
            assert not ok,(tag,"not RUP",i,row)
            if row==[0]:
                rows=rows[:i+1]
                break
            ck.add_clause(row[:-1])
    nv=max(abs(x) for cl in C for x in cl)
    cnf=(f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,cl))+" 0\n" for cl in C)).encode()
    rup="".join(" ".join(map(str,r))+"\n" for r in rows).encode()
    for ext,data in [("cnf",cnf),("rup",rup)]:
        (root/(tag+"."+ext+".gz")).write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
    return len(rows),hashlib.sha256(cnf+b"\0"+rup).hexdigest()[:20]

def solve(lengths,b,budget):
    n,c,C,E,Q,paths=instance(lengths,b)
    tag="p"+"-".join(map(str,lengths))+"_b"+str(b)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is True:
            verify_model(n,c,E,Q,paths,lengths,sol.get_model())
            return "S"
        if ans is None: return "?"
        steps,digest=checked(C,sol.get_proof(),tag)
        print("RUP",tag,"n",n,"q4",c,"steps",steps,"digest",digest,flush=True)
        return "U"

# For one path b and a are its numbers of matched predecessors and
# successors. A checked obstruction persists if either end is extended.
U=[]
S=[]
def single(b,a,budget):
    if any(x<=b and y<=a for x,y in U): return "u"
    if any(x>=b and y>=a for x,y in S): return "s"
    status=solve((1+b+a,),b,budget)
    if status=="U": U.append((b,a))
    if status=="S": S.append((b,a))
    return status

print("S=directly verified trimmed model, U=RUP, lowercase=by trimming, ?=unknown",flush=True)
for total in [9,12,7,10,8,11,13,14,15]:
    if monotonic()-start>190: break
    row=[]
    for b in range(total+1):
        if monotonic()-start>205: break
        row.append(single(b,total-b,24000))
    print("one path b+a",total,"in increasing b","".join(row),flush=True)
print("minimal checked one-path obstructions (b,a)",
      sorted((x,y) for x,y in U if not any((u,v)!=(x,y) and u<=x and v<=y for u,v in U)),
      flush=True)

# For two paths we do not fix which path owns which Q or how the b
# predecessors are distributed. All interleavings on both sides are free.
for lengths in [(8,8),(9,7),(10,6),(8,7),(7,7)]:
    total=sum(lengths)-2
    for b in dict.fromkeys([0,total,total//2,1,total-1,total//2-1,total//2+1]):
        if monotonic()-start>255: break
        status=solve(lengths,b,18000)
        print("two paths",lengths,"before/after",(b,total-b),status,flush=True)
    if monotonic()-start>255: break
print("elapsed",round(monotonic()-start,1),flush=True)
```
