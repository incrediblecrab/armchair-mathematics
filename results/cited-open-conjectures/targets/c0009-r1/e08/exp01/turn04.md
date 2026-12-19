```python
from itertools import combinations, permutations
from time import monotonic
from threading import Timer
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import shutil
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
W = Path(mkdtemp(prefix="p10_pairtips_", dir="."))
print("Artifacts:", W.resolve(), flush=True)
n = 22
V = range(n)
pairs = list(combinations(V, 2))
p, f = IDPool(), CNF()
E = {e:p.id() for e in pairs}
def edge(i,j):
    return E[min(i,j),max(i,j)]
def add(*c):
    f.append(list(c))

for i,j,h in combinations(V,3):
    add(-E[i,j],-E[i,h],-E[j,h])
for i in V:
    f.extend(CardEnc.atmost([edge(i,j) for j in V if i!=j],bound=9,
                            vpool=p,encoding=EncType.seqcounter).clauses)
# Maximality, with existential witnesses rather than equivalences.
for i,j in pairs:
    ws = []
    for h in V:
        if h not in (i,j):
            w = p.id()
            ws.append(w)
            add(-w,edge(i,h))
            add(-w,edge(j,h))
    add(E[i,j],*ws)

# F: k-path starting at the indicated end of [i,j], going inward.
# T: k-path ending at that vertex from outside (previous vertex on
# the far side of the interval). Direction 0 indicates the left end.
F,T = {},{}
for k in range(2,11):
    for d in (0,1):
        for i,j in pairs:
            for outside,A in ((False,F),(True,T)):
                if outside:
                    same,opp = (i,n-j) if d==0 else (n-1-j,i+1)
                    if same<(k-1)//2 or opp<k//2:
                        continue
                    a,b = (i-1,j) if d==0 else (i,j+1)
                else:
                    if j-i+1<k:
                        continue
                    a,b = (i+1,j) if d==0 else (i,j-1)
                pos = []
                if k<10:
                    z = p.id()
                    A[k,d,i,j] = z
                    pos = [z]
                    if k>2:
                        add(-z,A[k-1,d,i,j])
                if k==2:
                    add(E[i,j],*pos)
                elif (k-1,1-d,a,b) in A:
                    add(E[i,j],-A[k-1,1-d,a,b],*pos)
for outside,A in ((False,F),(True,T)):
    for (k,d,i,j),z in A.items():
        a,b = (((i,j+1) if d==0 else (i-1,j)) if outside
               else ((i,j-1) if d==0 else (i+1,j)))
        if (k,d,a,b) in A:
            add(-A[k,d,a,b],z)
for (k,d,i,j),z in T.items():
    a,b = (i,j-1) if d==0 else (i+1,j)
    if (11-k,d,a,b) in F:
        add(-z,-F[11-k,d,a,b])

# M[k,d,i,j]: some k-path of orientation d inside [i,j].
# The ordered bounds through k=7 were independently RUP-checked in turn 3.
bounds = {2:3,3:5,4:8,5:10,6:13,7:15}
M = {}
for (k,d,i,j),z in F.items():
    m = p.id()
    M[k,d,i,j] = m
    add(-z,m)
    if j-i+1==bounds.get(k):
        add(m)
for (k,d,i,j),m in M.items():
    for a,b in ((i+1,j),(i,j-1)):
        if (k,d,a,b) in M:
            add(-M[k,d,a,b],m)

# A robust tip means there are two eligible tips joined by a BLUE
# edge. Any vertex on the other side is red-adjacent to at least one.
# This works both for inward starts and for endpoints of exterior
# prefixes. Importantly, the two witnessing paths need not be disjoint:
# only one of them will ever be used in a concatenation.
for outside,A in ((False,F),(True,T)):
    R = {}
    for k in range(1,10):
        for d in (0,1):
            for i,j in pairs:
                if k>1 and (k,d,i,j) not in A:
                    # For inside paths feasibility is interval length. For
                    # outside paths feasibility increases with available
                    # exterior room, so an earlier tip cannot be missed.
                    continue
                z = p.id()
                R[k,d,i,j] = z
                v = i if d==0 else j
                if outside:
                    others = range(i) if d==0 else range(j+1,n)
                else:
                    others = range(i+1,j+1) if d==0 else range(i,j)
                for u in others:
                    a,b = (u,j) if d==0 else (i,u)
                    if k==1:
                        add(-edge(u,v),z)
                    elif (k,d,a,b) in A:
                        add(-edge(u,v),-A[k,d,i,j],-A[k,d,a,b],z)
    for (k,d,i,j),z in R.items():
        if outside:
            # Larger exterior domains retain any already robust pair.
            subs = ((i-1,j),(i,j+1))
            # Extend the exterior prefix to the first vertex inside
            # the opposite boundary, independent of the joining color.
            a,b = (i,j-1) if d==0 else (i+1,j)
        else:
            subs = ((i+1,j),(i,j-1))
            # Prepend the vertex immediately beyond the opposite boundary.
            a,b = (i,j+1) if d==0 else (i-1,j)
        for aa,bb in subs:
            if (k,d,aa,bb) in R:
                add(-R[k,d,aa,bb],z)
        if 0<=a<b<n:
            if k==9:
                add(-z)
            elif (k+1,1-d,a,b) in A:
                add(-z,A[k+1,1-d,a,b])
        if outside and (10-k,1-d,i+1,j-1) in M:
            add(-z,-M[10-k,1-d,i+1,j-1])

# Count red neighbors inward from v. An ordered k-path on m red
# neighbors can be prepended by v in the opposite orientation.
for v in V:
    for d in (0,1):
        prev = {}
        for t,h in enumerate(range(v+1,n) if d==0 else range(v-1,-1,-1),1):
            i,j = sorted((v,h))
            cur = {}
            for q in range(1,min(t,15)+1):
                z = p.id()
                cur[q] = z
                if q in prev:
                    add(-prev[q],z)
                add(edge(v,h),*([-prev[q-1]] if q>1 else []),z)
            for k,m in bounds.items():
                if m in cur:
                    add(-cur[m],F[k+1,d,i,j])
                if m in prev and (10-k,d,i,j) in T:
                    add(-prev[m],-T[10-k,d,i,j])
            prev = cur

# Exact branch-specific rooted C5. No host symmetry is imposed.
P = [{0:None}]+[{i:p.id() for i in range(r,n-4+r)} for r in range(1,5)]
for r in range(1,5):
    add(*P[r].values())
    for u,v in combinations(P[r].values(),2):
        add(-u,-v)
    if r>1:
        for i,u in P[r-1].items():
            for j,v in P[r].items():
                if i>=j:
                    add(-u,-v)
def anchor(order):
    cyc = {tuple(sorted((order[t-1],order[t]))) for t in range(5)}
    cls = []
    for r,s in combinations(range(5),2):
        for i,u in P[r].items():
            for j,v in P[s].items():
                if i<j:
                    cls.append(([-u] if r else [])+[-v,E[i,j] if (r,s) in cyc else -E[i,j]])
    return cls

def recount(model):
    blue = {e for e,z in E.items() if z in model}
    print("BLUE",sorted(blue),flush=True)
    b = [[False]*n for _ in V]
    for i,j in blue:
        b[i][j] = b[j][i] = True
    paths = [(0,9,1,8,2,7,3,6,4,5),(9,0,8,1,7,2,6,3,5,4)]
    hits = [0,0]
    ten = triples = tri = 0
    for s in combinations(V,10):
        ten += 1
        for d,t in enumerate(paths):
            hits[d] += not any(b[s[i]][s[j]] for i,j in zip(t,t[1:]))
    for i,j,k in combinations(V,3):
        triples += 1
        tri += b[i][j] and b[j][k] and b[i][k]
    print("ten-subsets, direct, reflected, triples, triangles:",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

def verify(cnf,pf,deadline):
    count = 0
    with Minisat22(bootstrap_with=CNF(from_file=str(cnf)).clauses) as chk,pf.open("rb") as stream:
        bad = not chk.propagate()[0]
        for line in stream:
            if line.startswith(b"d"):
                continue
            c = list(map(int,line.split()))
            if not c:
                continue
            assert c.pop()==0
            if not bad and chk.propagate(assumptions=[-x for x in c])[0]:
                raise ValueError(("non-RUP",count+1,c))
            count += 1
            if not c:
                return count,True
            if not bad:
                bad = not chk.add_clause(c,no_return=False)
            if count%4096==0 and monotonic()>deadline:
                return count,False
    return count,bad

orders = [(0,)+s for s in permutations(range(1,5)) if s[0]<s[-1]]
print("Base vars, clauses:",p.top,len(f.clauses),"orders:",orders,flush=True)
for idx in [0,11,1,2,3,4,5,6,7,8,9,10]:
    remaining = start+280-monotonic()
    if remaining<14:
        break
    g = CNF(from_clauses=f.clauses+anchor(orders[idx]))
    cnf,pf = W/("b%d.cnf"%idx),W/("b%d.drup"%idx)
    g.to_file(str(cnf))
    with cnf.open("rb") as inp:
        import hashlib
        ch = hashlib.file_digest(inp,"sha256").hexdigest()
    print("branch",idx,orders[idx],g.nv,len(g.clauses),ch,flush=True)
    with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
        timer = Timer(min(148 if idx==0 else 85,remaining-9),s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("status",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,2),flush=True)
        if ans is True:
            recount(set(s.get_model()))
            break
        if ans is None:
            continue
        s.prfile.seek(0)
        with pf.open("wb") as out:
            shutil.copyfileobj(s.prfile,out)
    with pf.open("rb") as inp:
        print("proof",pf.stat().st_size,hashlib.file_digest(inp,"sha256").hexdigest(),flush=True)
    count,verified = verify(cnf,pf,start+288)
    print("branch",idx,"RUP additions",count,"verified through contradiction",verified,flush=True)
```
