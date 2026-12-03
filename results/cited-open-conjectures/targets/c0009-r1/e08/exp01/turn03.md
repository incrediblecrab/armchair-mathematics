```python
from itertools import combinations, permutations
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22
import shutil

start = monotonic()
work = Path(mkdtemp(prefix="p10c3_", dir="."))
print("Artifacts:", work.resolve(), flush=True)

def solve(f, tag, budget, recount=None):
    cnf, pf = work/(tag+".cnf"), work/(tag+".drup")
    f.to_file(str(cnf))
    print(tag, "vars", f.nv, "clauses", len(f.clauses),
          "CNF sha256", sha256(cnf.read_bytes()).hexdigest(), flush=True)
    with Glucose4(bootstrap_with=f.clauses, with_proof=True) as s:
        timer = Timer(budget, s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag, "status", ans, "conflicts", s.accum_stats()["conflicts"],
              "elapsed", round(monotonic()-start, 2), flush=True)
        if ans is True and recount is not None:
            recount(set(s.get_model()))
        if ans is not False:
            return False
        s.prfile.seek(0)
        with pf.open("wb") as out:
            shutil.copyfileobj(s.prfile, out)
    # Ignore deletions: retaining proved clauses is sound for RUP.
    # The checker never calls solve(), only unit propagation.
    additions, digest = 0, sha256()
    with Minisat22(bootstrap_with=CNF(from_file=str(cnf)).clauses) as chk, pf.open("rb") as stream:
        inconsistent = not chk.propagate()[0]
        empty = False
        for line in stream:
            digest.update(line)
            if empty or line.startswith(b"d"):
                continue
            c = list(map(int, line.split()))
            if not c:
                continue
            assert c.pop() == 0
            if not inconsistent and chk.propagate(assumptions=[-x for x in c])[0]:
                raise ValueError((tag, "failed RUP", additions+1, c))
            additions += 1
            if c:
                if not inconsistent:
                    inconsistent = not chk.add_clause(c, no_return=False)
            else:
                empty = True
        if not empty:
            assert inconsistent, (tag, "missing empty clause")
    print(tag, "verified RUP additions", additions, "proof sha256", digest.hexdigest(),
          "elapsed", round(monotonic()-start, 2), flush=True)
    return True

def zig(k):
    return [h//2 if h%2 == 0 else k-1-h//2 for h in range(k)]

bounds = {}
for k,m,seconds in [(2,3,2),(3,5,2),(4,8,2),(5,10,3),(6,13,5),(7,15,8),(8,18,14)]:
    f = CNF()
    e = {p:t for t,p in enumerate(combinations(range(m),2),1)}
    for i,j,h in combinations(range(m),3):
        f.append([-e[i,j],-e[i,h],-e[j,h]])
    a = zig(k)
    for s in combinations(range(m),k):
        f.append([e[min(s[i],s[j]),max(s[i],s[j])] for i,j in zip(a,a[1:])])
    if solve(f, "ordered_%d_%d"%(k,m), seconds):
        bounds[k] = m
print("Checked one-orientation lemmas only:", bounds, flush=True)

n = 22
V = range(n)
pairs = list(combinations(V,2))
p, f = IDPool(), CNF()
add = f.append
edges = {q:p.id() for q in pairs}
def E(i,j):
    return edges[min(i,j),max(i,j)]
for i,j,h in combinations(V,3):
    add([-E(i,j),-E(i,h),-E(j,h)])
for i,j in pairs:
    ws = []
    for h in V:
        if h not in (i,j):
            w = p.id()
            ws.append(w)
            add([-w,E(i,h)])
            add([-w,E(j,h)])
    add([E(i,j),*ws])
for v in V:
    f.extend(CardEnc.atmost([E(v,u) for u in V if u!=v],bound=9,
                            vpool=p,encoding=EncType.seqcounter).clauses)

# I is an inward path starting at the end indicated by d in [i,j].
# O ends at that vertex; its preceding vertex is >=j (d=0) or <=i (d=1).
I,O = {},{}
for k in range(2,11):
    for d in (0,1):
        for i,j in pairs:
            for outer,A in ((False,I),(True,O)):
                if outer:
                    same,opp = (i,n-j) if d==0 else (n-1-j,i+1)
                    if same < (k-1)//2 or opp < k//2:
                        continue
                    hi,hj = (i-1,j) if d==0 else (i,j+1)
                else:
                    if j-i+1 < k:
                        continue
                    hi,hj = (i+1,j) if d==0 else (i,j-1)
                tail = []
                if k < 10:
                    z = p.id()
                    A[k,d,i,j] = z
                    tail = [z]
                    if k>2:
                        add([-z,A[k-1,d,i,j]])
                if k == 2:
                    add([E(i,j),*tail])
                else:
                    h = A.get((k-1,1-d,hi,hj))
                    if h:
                        add([E(i,j),-h,*tail])
for outer,A in ((False,I),(True,O)):
    for (k,d,i,j),z in A.items():
        if outer:
            u,v = (i,j+1) if d==0 else (i-1,j)
        else:
            u,v = (i,j-1) if d==0 else (i+1,j)
        h = A.get((k,d,u,v))
        if h:
            add([-h,z])
for (k,d,i,j),z in O.items():
    u,v = (i,j-1) if d==0 else (i+1,j)
    h = I.get((11-k,d,u,v))
    if h:
        add([-z,-h])

# If all marked starts are removed, the remaining ordered graph avoids
# that orientation of P_k. It therefore has fewer than m vertices.
for k,m in bounds.items():
    for d in (0,1):
        for r in V:
            vs = list(range(r+1)) if d==0 else list(range(n-1,r-1,-1))
            need = len(vs)-m+1
            if need<=0:
                continue
            zs = [I.get((k,d,min(r,v),max(r,v))) for v in vs]
            f.extend(CardEnc.atleast([z for z in zs if z],bound=need,
                                     vpool=p,encoding=EncType.seqcounter).clauses)
            for s in range(need):
                add([z for z in zs[s:s+m] if z])

# At least m red neighbors on the inward side of v supply a k-path
# starting from its opposite end. Prepending v gives a (k+1)-path.
for v in V:
    for d in (0,1):
        prev = {}
        vs = range(v+1,n) if d==0 else range(v-1,-1,-1)
        for t,h in enumerate(vs,1):
            cur = {}
            i,j = sorted((v,h))
            for q in range(1,min(t,max(bounds.values()))+1):
                z = p.id()
                cur[q] = z
                if q in prev:
                    add([-prev[q],z])
                add([E(v,h),*([-prev[q-1]] if q>1 else []),z])
            for k,m in bounds.items():
                if m in cur:
                    add([-cur[m],I[k+1,d,i,j]])
                outside = O.get((10-k,d,i,j))
                if outside and m in prev:
                    add([-outside,-prev[m]])
            prev = cur

# Select four distinct increasing nonzero positions. Their order on the
# cycle, not their positions in K22, is specified by one of 12 selectors.
P = [{0:None}] + [{v:p.id() for v in range(r,n-4+r)} for r in range(1,5)]
for r in range(1,5):
    add(list(P[r].values()))
    for u,v in combinations(P[r].values(),2):
        add([-u,-v])
    if r>1:
        for i,u in P[r-1].items():
            for j,v in P[r].items():
                if i>=j:
                    add([-u,-v])
Z = {q:p.id() for q in combinations(range(5),2)}
for (r,s),z in Z.items():
    for i,u in P[r].items():
        for j,v in P[s].items():
            if i<j:
                guard = ([-u] if r else [])+[-v]
                add([*guard,-z,E(i,j)])
                add([*guard,z,-E(i,j)])
selectors = []
for t in permutations(range(1,5)):
    if t[0]>t[-1]:
        continue
    a = (0,)+t
    cycle = {tuple(sorted((a[h-1],a[h]))) for h in range(5)}
    z = p.id()
    selectors.append(z)
    for q,h in Z.items():
        add([-z,h if q in cycle else -h])
assert len(selectors)==12
add(selectors)

def recount(model):
    blue = {q for q,z in edges.items() if z in model}
    print("Blue edges:", sorted(blue), flush=True)
    A = [[False]*n for _ in V]
    for i,j in blue:
        A[i][j] = A[j][i] = True
    orders = [(0,9,1,8,2,7,3,6,4,5),(9,0,8,1,7,2,6,3,5,4)]
    hits = [0,0]
    ten = tri = triples = 0
    for s in combinations(V,10):
        ten += 1
        for d,t in enumerate(orders):
            hits[d] += not any(A[s[i]][s[j]] for i,j in zip(t,t[1:]))
    for i,j,k in combinations(V,3):
        triples += 1
        tri += A[i][j] and A[j][k] and A[i][k]
    print("ten-subsets, identity, reflection, triples, blue triangles:",
          ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

solve(f,"joint_all12",max(1,int(244-(monotonic()-start))),recount)
```
