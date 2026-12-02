```python
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import os
from pysat.solvers import Glucose4, Minisat22

n = 27
E = {p: i for i, p in enumerate(combinations(range(n), 2), 1)}
def edge(i, j):
    return E[min(i,j), max(i,j)]

F = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv

# Every clockwise representation of the same red obstruction is valid:
# two disjoint clockwise two-edge paths and the closing edge. This does
# not rotate the blue path or impose rotational symmetry on the colouring.
P = {}
for i in range(n):
    for d in range(2, n-2):
        j = (i+d) % n
        p = P[i,j] = fresh()
        for u in range(1,d):
            h = (i+u) % n
            F.append([-edge(i,h), -edge(h,j), p])
red_expansions = 0
for i in range(n):
    for d in range(2,n-2):
        h = (i+d) % n
        for t in range(2,n-d):
            j = (h+t) % n
            F.append([-P[i,h], -P[h,j], -edge(i,j)])
            red_expansions += (d-1)*(t-1)
assert red_expansions == 5*80730
nr = len(F)

# Exact scan gate v <=> old OR (AND term).
def step(old, *term):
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
    suffix = {}
    prev = None
    for c in range(f-3,1,-1):
        prev = suffix[c] = step(prev,I[c,f],-E[c,f])
    prev = None
    for b in range(1,f-3):
        prev = step(prev,O[b,f],-E[b,f])
        F.append([-prev,-suffix[b+1]])

blue_expansions = sum(b*(n-1-f)*((f-c-1)*(f-c-2)//2)
                      for f in range(5,n-1) for b in range(1,f-3)
                      for c in range(b+1,f-2))
assert blue_expansions == 888030
dimacs = ("p cnf %d %d\n"%(nv,len(F)) +
          "".join(" ".join(map(str,c))+" 0\n" for c in F)).encode()
print("unrestricted base",nv,len(F),"red clauses",nr,
      "sha256",sha256(dimacs).hexdigest(),
      "expanded red/blue",red_expansions,blue_expansions,flush=True)

W = "0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000"
w = dict(zip(combinations(range(26),2),W,strict=True))
labels = list(range(26))
labels.insert(6,6)
phases = [v if labels[i]!=labels[j] and w[labels[i],labels[j]]=="1" else -v
          for (i,j),v in E.items()]

def count(bits):
    r = [[0]*n for _ in range(n)]
    for (i,j),x in zip(E,bits,strict=True):
        r[i][j] = int(x)
    return (sum(r[a][b]&r[b][c]&r[c][d]&r[d][e]&r[a][e]
                for a,b,c,d,e in combinations(range(n),5)),
            sum(not(r[a][g]|r[b][g]|r[b][f]|r[c][f]|r[c][e]|r[d][e])
                for a,b,c,d,e,f,g in combinations(range(n),7)))

# Disjoint exhaustive partition, not witness restrictions. Keeping each
# proof separate allows a finished branch to be replayed and checked.
pivots = [E[0,26], E[1,26], E[0,25], E[1,25]]
order = [0,15,3,12,5,10,6,9,1,14,2,13,4,11,7,8]
print("cube bit j = red on 1-based pair",
      [(1,27),(2,27),(1,26),(2,26)],"least significant bit first",flush=True)

def rupcheck(path, units, deadline):
    digest = sha256()
    added = 0
    with Minisat22(bootstrap_with=F+[[x] for x in units]) as ck, path.open("rb") as pf:
        for line in pf:
            if line.startswith(b"d"):
                continue
            row = list(map(int,line.split()))
            assert row and row[-1]==0
            c = row[:-1]
            ok,_ = ck.propagate(assumptions=[-x for x in c])
            if ok:
                return "NOT RUP",added,c[:20]
            digest.update(line)
            added += 1
            if not c:
                return "VERIFIED",added,digest.hexdigest()
            ck.add_clause(c)
            if added%2048==0 and monotonic()>deadline:
                return "verification time limit",added,digest.hexdigest()
    return "no empty clause",added,digest.hexdigest()

started = monotonic()
finished = []
unknown = []
pending = []
found = False
with TemporaryDirectory(prefix="mc5-ap7-cubes-") as tmp:
    for m in order:
        if monotonic()-started>239:
            break
        units = [v if m>>j&1 else -v for j,v in enumerate(pivots)]
        s = Glucose4(bootstrap_with=F+[[x] for x in units],with_proof=True)
        s.set_phases(phases)
        before = monotonic()
        ans = None
        for chunk in range(6):
            s.conf_budget(30000)
            ans = s.solve_limited()
            if ans is not None or monotonic()-started>242:
                break
        print("cube",m,"answer",ans,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-before,2),flush=True)
        if ans is True:
            model = set(s.get_model())
            bits = "".join("1" if v in model else "0" for v in E.values())
            direct = count(bits)
            print("lex 1=red",bits,"red/80730 and blue/888030",direct,flush=True)
            assert direct==(0,0)
            s.delete()
            found = True
            break
        if ans is None:
            unknown.append(m)
            s.delete()
            continue
        fd = os.dup(s.prfile.fileno())
        s.delete()
        path = Path(tmp)/("%02d.drat"%m)
        with os.fdopen(fd,"rb") as pf, path.open("wb") as out:
            pf.seek(0)
            while block := pf.read(1048576):
                out.write(block)
        pending.append((m,path,units))
    for m,path,units in pending:
        if monotonic()-started>276:
            break
        res = rupcheck(path,units,started+280)
        print("independent check cube",m,res,flush=True)
        if res[0]=="VERIFIED":
            finished.append(m)
print("SAT witness",found,"verified UNSAT masks",finished,
      "solver UNSAT masks",[m for m,_,_ in pending],
      "budget-exhausted masks",unknown,flush=True)
```
