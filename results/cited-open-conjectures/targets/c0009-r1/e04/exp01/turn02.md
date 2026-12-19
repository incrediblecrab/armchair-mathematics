```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
from collections import Counter
import gzip
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="anchor74-joint-", dir="."))
old = Path("anchor74-8_eppj6e")
print("artifacts", out, "previous artifacts available", old.is_dir(), flush=True)

n = 21
F, labels, ids = [], [None], {}
def var(key):
    v = len(labels)
    labels.append(key)
    ids[key] = v
    return v

B = {(i,j):var(("B",i,j)) for i,j in combinations(range(n),2)}
H = {}
for gap in range(1,n):
    for i in range(n-gap):
        j = i+gap
        for t in range(2,min(7,gap+1)+1):
            for s in (0,1):
                dest = [] if t == 7 else [var(("H",i,j,t,s))]
                if dest:
                    H[i,j,t,s] = dest[0]
                    if t > 2:
                        F.append([-dest[0],H[i,j,t-1,s]])
                ii,jj = (i,j-1) if s == 0 else (i+1,j)
                if (ii,jj,t,s) in H:
                    F.append([-H[ii,jj,t,s]]+dest)
                guard = [] if t == 2 else [-H[i+1,j,t-1,1] if s == 0 else -H[i,j-1,t-1,0]]
                F.append([B[i,j]]+guard+dest)
T = {}
for i,k in combinations(range(n),2):
    if k-i < 2:
        continue
    h = T[i,k] = var(("T",i,k))
    ws = []
    for j in range(i+1,k):
        w = var(("W",i,j,k))
        ws.append(w)
        a,b = B[i,j],B[j,k]
        F.extend(([-w,a],[-w,b],[-a,-b,w],[-w,h]))
    F.append([-h]+ws)
for i,j,k,l in combinations(range(n),4):
    F.append([-B[i,j],-B[j,k],-B[k,l],-B[i,l]])
for i,j,k in combinations(range(n),3):
    if (i,j) in T:
        F.append([-T[i,j],-B[j,k],-B[i,k]])
    if (j,k) in T:
        F.append([-B[i,j],-T[j,k],-B[i,k]])

mirror = {}
for v,key in enumerate(labels[1:],1):
    kind,*p = key
    if kind == "H":
        i,j,t,s = p
        r = (kind,20-j,20-i,t,1-s)
    else:
        r = (kind,*(20-i for i in reversed(p)))
    mirror[v],mirror[-v] = ids[r],-ids[r]
def canon(c):
    return tuple(sorted(c))
FS = {canon(c) for c in F}
assert {canon(mirror[v] for v in c) for c in F} == FS
assert len(labels)-1 == 3450 and len(F) == 18575

cases = [(x,y,z,s) for x,y,z in combinations(range(n),3)
         if y-x >= 2 and z-y >= 2 for s in (1,-1)]
def ass(c):
    x,y,z,s = c
    return [T[x,y],T[y,z],s*B[x,z]]
def flip(c):
    x,y,z,s = c
    return (20-z,20-y,20-x,s)

extra = set()
def both(c):
    extra.add(canon(c))
    extra.add(canon(mirror[v] for v in c))

if old.is_dir():
    with gzip.open(old/"base.cnf.gz","rt") as fp:
        assert fp.readline().split() == ["p","cnf","3450","18575"]
        for c in F:
            assert list(map(int,fp.readline().split())) == list(c)+[0]
        assert not fp.read()
    dig = sha256()
    with gzip.open(old/"checked.rup.gz","rb") as fp:
        for line in fp:
            dig.update(line)
            if line.count(b" ") <= 7:
                a = list(map(int,line.split()))
                assert a.pop() == 0
                both(a)
    assert dig.hexdigest() == "6c3aad0af69938484ed30ebd652c2d55379438294f12e0c8f396dd9971c59c5f"
    previous = {tuple(map(int,line.split())) for line in (old/"verified.txt").read_text().splitlines()}
    assert len(previous) == 860
    for case in previous:
        both([-v for v in ass(case)])
    print("previously checked branches including reflections",len(previous|{flip(c) for c in previous}),
          "selected certified clauses including reflections",len(extra),flush=True)

# Derive blockers by propagation only. A reflected blocker is sound because
# the *entire* base CNF was checked above to be invariant under this map.
initial = sorted(extra-FS)
def dimacs(c):
    return " ".join(map(str,(*c,0)))+"\n"
G = F+initial
ck = Minisat22(bootstrap_with=G)
covered = set()
new = []
for _ in range(6):
    before = len(covered)
    for c in cases:
        if c in covered:
            continue
        if not ck.propagate(assumptions=ass(c))[0]:
            for d in (c,flip(c)):
                if d not in covered:
                    clause = [-v for v in ass(d)]
                    ck.add_clause(clause)
                    new.append(clause)
                    covered.add(d)
    if len(covered) == before:
        break
ck.delete()
G += new
print("branches independently excluded before joint solve",dict(Counter(c[-1] for c in covered)),
      "elapsed",round(monotonic()-start,1),flush=True)
if len(covered) == len(cases):
    print("ALL 1938 BRANCHES CERTIFIED BY RUP AND REFLECTION",flush=True)
    raise SystemExit

# A single assumption-free refutation certifies every remaining branch.
# A selector for y requires a nonempty left and right witness set for
# some x,z. It does not constrain xz. Reflection takes every y>10 to y<10.
mids = sorted({c[1] for c in cases if c not in covered and c[1] <= 10})
selectors = []
for y in mids:
    m = var(("M",y))
    selectors.append(m)
    G.append([-m]+[T[x,y] for x in range(y-1)])
    G.append([-m]+[T[y,z] for z in range(y+2,n)])
G.append(selectors)
with gzip.open(out/"joint.cnf.gz","wt",compresslevel=1) as fp:
    fp.write(f"p cnf {len(labels)-1} {len(G)}\n")
    for cl in G:
        fp.write(dimacs(cl))
print("joint formula",len(labels)-1,len(G),"middle representatives",mids,flush=True)
sol = Glucose4(bootstrap_with=G,with_proof=True)
result = None
while result is None and monotonic()-start < 157:
    sol.conf_budget(30000)
    result = sol.solve_limited()
    if sol.accum_stats()["conflicts"] % 150000 < 30100 or result is not None:
        print("joint solve",result,"conflicts",sol.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
if result is True:
    pos = set(sol.get_model())
    blue = {e for e,v in B.items() if v in pos}
    def redpath(p):
        return all(tuple(sorted(e)) not in blue for e in zip(p,p[1:]))
    d=f=k=0
    for q in combinations(range(n),7):
        d += redpath([q[i] for i in (0,6,1,5,2,4,3)])
        f += redpath([q[i] for i in (6,0,5,1,4,2,3)])
    for i,j,l,r in combinations(range(n),4):
        k += all(e in blue for e in ((i,j),(j,l),(l,r),(i,r)))
    witnesses = [(x,u,y,v,z) for x,u,y,v,z in combinations(range(n),5)
                 if all(e in blue for e in ((x,u),(u,y),(y,v),(v,z)))]
    print("SAT blue edges",sorted(blue),"direct/reflected/cycle",d,f,k,"anchor",witnesses[:1],flush=True)
    assert (d,f,k)==(0,0,0) and witnesses
    raise SystemExit

raw = sol.get_proof()
sol.delete()
with gzip.open(out/"joint.drup.gz","wt",compresslevel=1) as fp:
    for line in raw:
        fp.write(line+"\n")
print("saved full proof stream",len(raw),"lines","solver result",result,flush=True)
check = Minisat22()
badroot = False
for cl in G:
    if not check.add_clause(cl,no_return=False):
        badroot = True
        break
good = skipped = processed = 0
dig = sha256()
with gzip.open(out/"joint.checked.gz","wt",compresslevel=1) as fp:
    for line in raw:
        if badroot or monotonic()-start > 284:
            break
        processed += 1
        if not line or line.startswith("d"):
            continue
        a = list(map(int,line.split()))
        assert a.pop() == 0
        if check.propagate(assumptions=[-v for v in a])[0]:
            skipped += 1
            continue
        good += 1
        fp.write(line+"\n")
        dig.update((line+"\n").encode())
        badroot = not check.add_clause(a,no_return=False)
    if not badroot:
        badroot = not check.propagate(assumptions=[])[0]
    if badroot:
        fp.write("0\n")
check.delete()
print("joint root contradiction independently verified",badroot,"proof lines processed",processed,
      "RUP additions",good,"skipped",skipped,"additions sha256",dig.hexdigest(),
      "elapsed",round(monotonic()-start,1),flush=True)
```
