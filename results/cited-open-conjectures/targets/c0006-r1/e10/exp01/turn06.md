```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
import os
from pysat.solvers import Glucose4, Minisat22

n = 27
V = range(n)
E = {p:u for u,p in enumerate(combinations(V,2),1)}
def edge(i,j):
    return E[min(i,j),max(i,j)]

F = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv
def step(old,*term):
    if old is None and len(term)==1:
        return term[0]
    v = fresh()
    prev = [] if old is None else [old]
    if prev:
        F.append([-old,v])
    F.append([-x for x in term]+[v])
    for x in term:
        F.append([-v]+prev+[x])
    return v

P = {}
for i in V:
    for dist in range(2,n-2):
        j = (i+dist)%n
        p = P[i,j] = fresh()
        for d in range(1,dist):
            h = (i+d)%n
            F.append([-edge(i,h),-edge(h,j),p])
for i,h in P:
    dist = (h-i)%n
    for d in range(2,n-dist):
        j = (h+d)%n
        F.append([-P[i,h],-P[h,j],-edge(i,j)])

A,O,D,I = {},{},{},{}
for g in range(6,n):
    prev = None
    for b in range(1,g-4):
        prev = A[b,g] = step(prev,-E[b-1,g])
for b in range(1,n-5):
    prev = None
    for g in range(n-1,b+4,-1):
        prev = O[b,g-1] = step(prev,A[b,g],-E[b,g])
for e in range(4,n-2):
    prev = None
    for c in range(e-2,1,-1):
        prev = D[c,e] = step(prev,-E[c+1,e])
for c in range(2,n-4):
    prev = None
    for e in range(c+2,n-2):
        prev = I[c,e+1] = step(prev,D[c,e],-E[c,e])
for f in range(5,n-1):
    sfx = {}
    prev = None
    for c in range(f-3,1,-1):
        prev = sfx[c] = step(prev,I[c,f],-E[c,f])
    prev = None
    for b in range(1,f-3):
        prev = step(prev,O[b,f],-E[b,f])
        F.append([-prev,-sfx[b+1]])

# If P[v,u] is witnessed and u,x,y,v occur in that clockwise order,
# then red ux and yv force blue xy: red xy would close a monotone C5.
# Four low x's and three high y's therefore force the forbidden AP7.
# Across the order cut the low vertices may instead be the four y's.
# Encode these redundant consequences by shared star-degree scans.
orig = (nv,len(F))
def scan(v,seq,k):
    prev = {}
    result = {}
    for j in seq:
        curr = {}
        x = edge(v,j)
        for t in range(1,min(k,len(prev)+1)+1):
            if t==1 and not prev:
                z = x
            else:
                z = fresh()
                if t in prev:
                    F.append([-prev[t],z])
                F.append(([-prev[t-1]] if t>1 else [])+[-x,z])
            result[j,t] = curr[t] = z
        prev = curr
    return result

up = [scan(i,range(i+1,n),4) for i in V]
down = [scan(i,range(i-1,-1,-1),4) for i in V]
left = [scan(i,range(i),4) for i in V]
right = [scan(i,range(n-1,i,-1),3) for i in V]
startcuts = len(F)
cutcounts = [0]*4
def cut(kind,p,lo,hi):
    if p is not None and lo is not None and hi is not None:
        F.append([-p,-lo,-hi])
        cutcounts[kind] += 1

for i,j in E:
    p,q = P.get((i,j)),P.get((j,i))
    for s in range(i+1,j):
        cut(0,q,up[i].get((s-1,4)),down[j].get((s,3)))
    cut(1,p,down[i].get((0,4)),up[j].get((n-1,3)))
    for s in range(j+1,n):
        cut(2,p,up[j].get((s-1,4)),right[i].get((s,3)))
    for s in range(1,i):
        cut(3,p,left[j].get((s-1,4)),down[i].get((s,3)))
assert sum(cutcounts)==len(F)-startcuts

def fingerprint(F):
    h = sha256(f"p cnf {nv} {len(F)}\n".encode())
    for clause in F:
        h.update((" ".join(map(str,clause))+" 0\n").encode())
    return h.hexdigest()
print("original",orig,"star-strengthened unrestricted CNF",nv,len(F),
      "four families",cutcounts,"sha256",fingerprint(F),flush=True)

hint = "000001111101111111111110100000000011111111111111111000000011111111111111111001111111111111111110100011111111111111111010111111111111111111010000010111111111111110001011111011111111001010111111111111010101111111111110000011111111111000000101111111000111111111110000100111111000101111111101011111110000000101000011111000001010011111000101001010000000000"
phases = [u if b=="1" else -u for u,b in zip(E.values(),hint,strict=True)]
def certify(model):
    positive = set(model)
    bits = "".join("1" if u in positive else "0" for u in E.values())
    r = dict(zip(E,map(int,bits),strict=True))
    reds = sum(r[a,b]&r[b,c]&r[c,d]&r[d,e]&r[a,e]
               for a,b,c,d,e in combinations(V,5))
    blues = sum(not(r[a,g]|r[b,g]|r[b,f]|r[c,f]|r[c,e]|r[d,e])
                for a,b,c,d,e,f,g in combinations(V,7))
    print("lex 1=red",bits,"red/80730 and blue/888030:",reds,blues,flush=True)
    assert (reds,blues)==(0,0)

clock = monotonic()
def run(units,search_end,verify_end):
    formula = F+[[u] for u in units]
    solver = Glucose4(bootstrap_with=formula,with_proof=True)
    solver.set_phases(phases)
    ans = None
    while ans is None and monotonic()-clock<search_end:
        solver.conf_budget(18000)
        ans = solver.solve_limited()
    print("units",units,"answer",ans,"conflicts",solver.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-clock,2),flush=True)
    if ans is True:
        certify(solver.get_model())
        solver.delete()
        return True
    if ans is None:
        solver.delete()
        return None
    fd = os.dup(solver.prfile.fileno())
    solver.delete()
    with os.fdopen(fd,"rb") as pf, Minisat22(bootstrap_with=formula) as ck:
        pf.seek(0)
        h = sha256()
        additions = 0
        for line in pf:
            if line.startswith(b"d"):
                continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            c = row[:-1]
            ok,_ = ck.propagate(assumptions=[-x for x in c])
            if ok:
                print("not RUP at addition",additions+1,flush=True)
                return None
            additions += 1
            h.update(line)
            if not c:
                print("RUP verified through empty",additions,h.hexdigest(),
                      "units",units,"elapsed",round(monotonic()-clock,2),flush=True)
                return False
            ck.add_clause(c)
            if additions%4096==0 and monotonic()-clock>verify_end:
                print("only a RUP prefix",additions,h.hexdigest(),flush=True)
                return None
    raise RuntimeError("no empty clause")

units = [-E[0,26],-E[1,26]]
result = run(units,42,112)
if result is not True:
    if result is False:
        F.append([-u for u in units])
        print("merged masks 0,4,8,12; appended verified consequence",F[-1],flush=True)
    run([],224,281)
```
