```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# These upper bounds were proved and RUP-checked in turn 3.
upper = {1:1, 2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18}
clock = monotonic()

def build(n, m):
    pairs = list(combinations(range(n), 2))
    E = {p:i for i,p in enumerate(pairs,1)}
    T = len(E)+1
    nv = T
    clauses = [[T]]
    def add(*c):
        if T not in c:
            clauses.append([x for x in c if x != -T])
    def atmost(xs,k):
        nonlocal nv
        k -= xs.count(T)
        xs = [x for x in xs if abs(x)!=T]
        if k<0:
            clauses.append([])
        elif k==0:
            for x in xs: add(-x)
        elif len(xs)>k:
            enc = CardEnc.atmost(xs,k,top_id=nv,encoding=EncType.seqcounter)
            nv = enc.nv
            clauses.extend(enc.clauses)
    for i,j,k in combinations(range(n),3):
        add(-E[i,j],-E[i,k],-E[j,k])
    for i in range(n):
        atmost([E[min(i,j),max(i,j)] for j in range(n) if i!=j],m-1)

    layer = [{(i,j):T for i in range(n) for j in range(i,n)}]
    for t in range(1,m):
        nxt = {}
        for i in range(n):
            for j in range(n-1,i-1,-1):
                prev = (i-1,j) if t%2 else (i,j+1)
                if prev not in nxt:
                    nxt[i,j] = -T
                    continue
                skip, inner, r = nxt[prev],layer[-1][prev],E[prev]
                if inner == -T:
                    z = skip
                elif skip == -T and inner == T:
                    z = -r
                else:
                    nv += 1
                    z = nv
                    add(-skip,z)
                    add(r,-inner,z)
                    add(-z,skip,-r)
                    add(-z,skip,inner)
                nxt[i,j] = z
                if t>=3 and z != -T and layer[t-2][i,j]!=z:
                    add(-z,layer[t-2][i,j])
        layer.append(nxt)
        s = m-t
        if s==1:
            for i in range(n): add(-nxt[i,i])
        elif s in upper:
            for k in range(n):
                xs = ([nxt[k,j] for j in range(k,n)] if t%2 else
                      [nxt[i,k] for i in range(k+1)])
                atmost(xs,upper[s]-1)

    # A core of R_s vertices has an s-vertex path of either required
    # orientation. If two accessible outer endpoints have a red edge,
    # its start has a blue edge to at least one of them. Thus the
    # accessible endpoints outside the core must form a blue clique.
    extra = set()
    for s, length in upper.items():
        t = m-s
        if t<=0: continue
        for a in range(n-length+1):
            b = a+length-1
            X = ([(j,layer[t-1][a,j]) for j in range(b+1,n)] if t%2==0
                 else [(i,layer[t-1][i,b]) for i in range(a)])
            for (i,u),(j,v) in combinations(X,2):
                if u==-T or v==-T: continue
                c = {-E[i,j],-u,-v}-{-T}
                if not any(-x in c for x in c):
                    extra.add(tuple(sorted(c)))
    for c in sorted(extra): add(*c)
    print("instance", (n,m), "vars",nv,"clauses",len(clauses),
          "outer-clique clauses",len(extra),flush=True)
    return E, clauses

def verify(clauses,proof,deadline):
    if not proof or proof[-1].strip()!="0":
        return False,0
    with Minisat22(bootstrap_with=clauses) as chk:
        for i,line in enumerate(proof,1):
            if i%1024==0 and monotonic()>deadline: return False,i
            if line.startswith("d"): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=chk.propagate(assumptions=[-x for x in c])
            if ok: return False,i
            chk.add_clause(c)
        return True,len(proof)

def census(n,m,red):
    A=[set() for _ in range(n)]
    for i,j in red: A[i].add(j); A[j].add(i)
    for i,j in combinations(range(n),2):
        if j not in A[i] and not A[i].intersection(A[j]):
            red.add((i,j)); A[i].add(j); A[j].add(i)
    tri=sum(j in A[i] and k in A[i] and k in A[j]
            for i,j,k in combinations(range(n),3))
    perm=[h//2 if h%2==0 else m-1-h//2 for h in range(m)]
    ix=list(zip(perm,perm[1:]))
    ap=sum(all(S[q] not in A[S[p]] for p,q in ix)
           for S in combinations(range(n),m))
    addable=sum(not A[i].intersection(A[j]) for i,j in combinations(range(n),2)
                if j not in A[i])
    print("census n,m",n,m,"triples",comb(n,3),"triangles",tri,"subsets",comb(n,m),
          "blue paths",ap,"addable",addable,flush=True)
    print("red edges (1-based)",[(i+1,j+1) for i,j in sorted(red)],flush=True)
    assert tri==ap==addable==0

def test(n,m,limit,checklimit):
    E,F=build(n,m)
    with Glucose4(bootstrap_with=F,with_proof=True) as sol:
        timer=Timer(max(0.1,limit),sol.interrupt)
        timer.daemon=True
        now=monotonic()
        timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print("solve",n,m,ans,"sec",round(monotonic()-now,2),
              "conflicts",sol.accum_stats()["conflicts"],flush=True)
        if ans is True:
            pos=set(sol.get_model())
            census(n,m,{p for p,v in E.items() if v in pos})
        if ans is False:
            proof=sol.get_proof()
            print("proof lines",len(proof),flush=True)
            valid,processed=verify(F,proof,min(clock+287,monotonic()+checklimit))
            print("RUP verified",valid,"lines processed",processed,flush=True)
            return valid
    return False

for m,n,secs in [(9,20,45),(10,23,65)]:
    if test(n,m,secs,16): upper[m]=n
print("independently proved bounds used:",upper,flush=True)
if test(25,11,max(1,clock+258-monotonic()),27):
    print("certified equality at (3,11), using the enumerated N=24 witness from turn 3")
```
