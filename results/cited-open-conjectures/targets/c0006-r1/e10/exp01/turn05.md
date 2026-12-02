```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from tempfile import TemporaryFile
import os
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

n = 27
V = range(n)
E = {p:u for u,p in enumerate(combinations(V,2),1)}
def edge(i,j):
    return E[min(i,j),max(i,j)]

hint = "000001111101111111111110100000000011111111111111111000000011111111111111111001111111111111111110100011111111111111111010111111111111111111010000010111111111111110001011111011111111001010111111111111010101111111111110000011111111111000000101111111000111111111110000100111111000101111111101011111110000000101000011111000001010011111000101001010000000000"
phases = [u if b=="1" else -u for u,b in zip(E.values(),hint,strict=True)]
def copies(bits):
    r = dict(zip(E,map(int,bits),strict=True))
    reds = [p for p in combinations(V,5)
            if all(r[x,y] for x,y in zip(p,p[1:])) and r[p[0],p[-1]]]
    blues = [(a,b,c,d,e,f,g) for a,b,c,d,e,f,g in combinations(V,7)
             if not (r[a,g] or r[b,g] or r[b,f] or r[c,f] or r[c,e] or r[d,e])]
    return reds,blues

r0,b0 = copies(hint)
assert not r0 and len(b0)==1
a,b,c,d,e,f,g = b0[0]
print("sole AP7 traversal, 1-based:",tuple(v+1 for v in (a,g,b,f,c,e,d)))
repairs = []
for i,j in ((a,g),(b,g),(b,f),(c,f),(c,e),(d,e)):
    u = E[i,j]-1
    bits = hint[:u]+"1"+hint[u+1:]
    rr,bb = copies(bits)
    repairs.append(((i+1,j+1),len(rr),len(bb)))
print("single flips destroying that AP7: (edge,red,blue)",repairs,flush=True)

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
    for dist in range(2,n):
        j = (i+dist)%n
        p = P[i,j] = fresh()
        for t in range(1,dist):
            h = (i+t)%n
            F.append([-edge(i,h),-edge(h,j),p])
for i in V:
    for d1 in range(2,n-2):
        h = (i+d1)%n
        for d2 in range(2,n-d1):
            j = (h+d2)%n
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

# Three implied blue cliques per pivot v. L consists of red neighbours
# y lacking clockwise P(v,y); R uses P(y,v) instead. If two L-members
# in clockwise order from v had a red edge, the earlier one would
# witness P to the later. R is the opposite orientation. M consists
# of ALL vertices y witnessing both P(v,y) and P(y,v). For distinct
# M-members a,b in clockwise order from v, a red ab closes the red
# 5-cycle v -> (intermediate) -> a -> b -> (intermediate) -> v.
# Thus each group has size at most 6, independently of any phase hint.
base_len = len(F)
for v in (26,0,25,1,13):
    groups = [[],[],[]]
    for j in V:
        if j==v:
            continue
        uv = edge(v,j)
        for group,key in enumerate(((v,j),(j,v))):
            z = fresh()
            groups[group].append((j,z))
            F.append([-uv]+([P[key]] if key in P else [])+[z])
            F.append([-z,uv])
            if key in P:
                F.append([-z,-P[key]])
        if (v,j) in P and (j,v) in P:
            z = fresh()
            groups[2].append((j,z))
            F.extend([[-P[v,j],-P[j,v],z],[-z,P[v,j]],[-z,P[j,v]]])
    for group in groups:
        for (i,p),(j,q) in combinations(group,2):
            F.append([-p,-q,-edge(i,j)])
        cc = CardEnc.atmost([z for j,z in group],bound=6,top_id=nv,
                            encoding=EncType.seqcounter)
        nv = cc.nv
        F.extend(cc.clauses)

def dimacs_hash(formula):
    h = sha256(("p cnf %d %d\n"%(nv,len(formula))).encode())
    for clause in formula:
        h.update((" ".join(map(str,clause))+" 0\n").encode())
    return h.hexdigest()
print("unrestricted clique-strengthened CNF",nv,len(F),
      "extra clauses",len(F)-base_len,"sha256",dimacs_hash(F),flush=True)

clock = monotonic()
def run(units,seconds,check_seconds):
    formula = F+[[u] for u in units]
    solver = Glucose4(bootstrap_with=formula,with_proof=True)
    solver.set_phases(phases)
    deadline = monotonic()+seconds
    ans = None
    while ans is None and monotonic()<deadline:
        solver.conf_budget(18000)
        ans = solver.solve_limited()
    print("units",units,"answer",ans,"conflicts",solver.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-clock,2),flush=True)
    if ans is True:
        m = set(solver.get_model())
        bits = "".join("1" if u in m else "0" for u in E.values())
        rr,bb = copies(bits)
        print("SAT lex 1=red",bits,"red/80730 and blue/888030:",len(rr),len(bb),flush=True)
        assert not rr and not bb
        solver.delete()
        return True
    if ans is None:
        solver.delete()
        return None
    fd = os.dup(solver.prfile.fileno())
    solver.delete()
    verify_end = min(clock+277,monotonic()+check_seconds)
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
                print("independent RUP verified through empty",additions,h.hexdigest(),
                      "units",units,flush=True)
                return False
            ck.add_clause(c)
            if additions%4096==0 and monotonic()>verify_end:
                print("RUP verified only a prefix:",additions,h.hexdigest(),flush=True)
                return None
    raise RuntimeError("no empty clause")

# Try to merge masks 0,4,8 with the unresolved mask 12; then search
# the whole cube, using the merged consequence only if RUP-verified.
units = [-E[0,26],-E[1,26]]
result = run(units,58,50)
if result is not True:
    if result is False:
        F.append([-u for u in units])
    remaining = 215-(monotonic()-clock)
    if remaining>5:
        run([],remaining,60)
```
