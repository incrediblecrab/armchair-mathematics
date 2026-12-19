```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="fivepartite-w3-"))
script = work / "experiment.py"
script.write_text(r'''
from itertools import combinations, permutations, product
from pathlib import Path
from time import monotonic
import gzip, json, math
import numpy as np
from pysat.solvers import Glucose3, Minisat22

ROOT = Path(__file__).parent
V = range(10)
edges = [(i,j) for i,j in combinations(V,2) if i//2 != j//2]
assert len(edges) == 40
arc = [[0]*10 for _ in V]
for t,(i,j) in enumerate(edges,1):
    arc[i][j],arc[j][i] = t,-t
N = [[j for j in V if arc[i][j]] for i in V]

# A pair (v,d) prescribes the exact outdegree of an exceptional vertex.
patterns = [
    ((0,1),(1,2)), ((0,1),(1,6)),
    ((0,1),(2,2)), ((0,1),(2,6)),
    ((0,2),(1,2),(2,2)), ((0,2),(1,2),(2,6)),
    ((0,2),(1,6),(2,2)),
    ((0,2),(2,2),(4,2)), ((0,2),(2,2),(4,6))
]
G = [tuple(2*p[v//2]+((v%2)^((b>>(v//2))&1)) for v in V)
     for p in permutations(range(5)) for b in range(32)]
expected = {tuple(sorted(((a,d),(b,e)))) for a in V for b in V if a!=b
            for d in (1,7) for e in (2,6)}
expected.update(tuple(zip(s,ds)) for s in combinations(V,3)
                for ds in product((2,6),repeat=3))
covered = set()
placement_sizes = []
for pat in patterns:
    orbit = {tuple(sorted((p[v],8-d if rev else d) for v,d in pat))
             for p in G for rev in (False,True)}
    assert not covered.intersection(orbit)
    covered.update(orbit)
    placement_sizes.append(len(orbit))
assert covered == expected and len(covered) == 1320

def orders():
    for tail in permutations(range(1,10)):
        if tail[0]==1 or tail[-1]==1:
            continue
        p = (0,)+tail
        if all(x//2 != y//2 for x,y in zip(tail,tail[1:])):
            yield [-arc[p[i]][p[(i+1)%10]] for i in V]

C = np.array(list(orders()),dtype=np.int8)
assert len(C) == sum((-2)**i*math.comb(5,i)*math.factorial(9-i)
                     for i in range(6)) == 112512
bits = np.array([0]+[1<<i for i in range(40)],dtype=np.uint64)
B = bits[np.abs(C)]
need_pos = np.bitwise_or.reduce(np.where(C<0,B,0),axis=1)
need_neg = np.bitwise_or.reduce(np.where(C>0,B,0),axis=1)
del B

def representatives(pat):
    ev = tuple(v for v,d in pat)
    options = [[sum(1<<j for j in s) for s in combinations(N[v],d)]
               for v,d in pat]
    raw = {a for a in product(*options)
           if all(((a[i]>>ev[j])^(a[j]>>ev[i]))&1
                  for i,j in combinations(range(len(ev)),2) if arc[ev[i]][ev[j]])}
    group = [p for p in G if sorted((p[v],d) for v,d in pat)==list(pat)]
    left, reps = set(raw), []
    for a in sorted(raw):
        if a not in left:
            continue
        orbit = set()
        for p in group:
            image = {p[v]:sum(1<<p[j] for j in N[v] if (mask>>j)&1)
                     for v,mask in zip(ev,a)}
            orbit.add(tuple(image[v] for v in ev))
        assert orbit <= left
        left.difference_update(orbit)
        reps.append((a,len(orbit)))
    assert not left and sum(n for _,n in reps)==len(raw)
    return reps

def instance(pat,a):
    fixed = {}
    for (v,d),mask in zip(pat,a):
        assert mask.bit_count()==d
        for j in N[v]:
            t = arc[v][j]
            value = bool((mask>>j)&1) == (t>0)
            assert fixed.setdefault(abs(t),value)==value
    yes,no = (np.uint64(sum(1<<(t-1) for t,b in fixed.items() if b==val))
              for val in (True,False))
    rows = C[((need_pos & no)|(need_neg & yes))==0]
    # Restrict the full cycle CNF under the fixed incident orientations:
    # incompatible cycles are already forbidden; delete false literals otherwise.
    drop = np.zeros(41,dtype=bool)
    drop[list(fixed)] = True
    rows[drop[np.abs(rows)]] = 0
    cnf = [list(filter(None,row)) for row in rows.tolist()]
    nc = len(cnf)
    for v in V:
        if any(v==w for w,_ in pat):
            continue
        out = [arc[v][j] for j in N[v]]
        f = [t for t in out if abs(t) not in fixed]
        k = sum(fixed[abs(t)]==(t>0) for t in out if abs(t) in fixed)
        # Exclude six outgoing and six incoming arcs, after restriction.
        for lits,bound in (([-t for t in f],5-k),(f,5-(8-len(f)-k))):
            if bound < 0:
                cnf.append([])
            elif bound < len(f):
                cnf.extend(map(list,combinations(lits,bound+1)))
    return cnf,nc,fixed

def verify_model(fixed,model,pat):
    truth = {abs(t):t>0 for t in model}
    truth.update(fixed)
    out = [[j for j in N[v] if truth[abs(arc[v][j])]==(arc[v][j]>0)]
           for v in V]
    deg = list(map(len,out))
    indeg = [sum(v in row for row in out) for v in V]
    assert all(x+y==8 for x,y in zip(deg,indeg))
    assert [(v,d) for v,d in enumerate(deg) if not 3<=d<=5]==list(pat)
    score = sum(max(0,3-min(x,y))+int(min(x,y)==0) for x,y in zip(deg,indeg))
    dp = [[0]*10 for _ in range(1024)]
    dp[1][0] = 1
    for s in range(1,1024,2):
        for v in V:
            if dp[s][v]:
                for j in out[v]:
                    if not s & (1<<j):
                        dp[s|(1<<j)][j] += dp[s][v]
    h = sum(dp[-1][v] for v in V if 0 in out[v])
    assert score==3 and h==0
    return dict(outneighbors=out,outdegrees=deg,indegrees=indeg,Wprime=score,
                rooted_directed_Hamilton_count=h)

def solve_case(cnf,fixed,pat):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as s:
        if s.solve():
            return {"SAT":verify_model(fixed,s.get_model(),pat)}
        proof = s.get_proof()
    # Independent RUP replay: no solve calls in this checker. Ignore deletions;
    # unit-propagation conflicts remain conflicts in the stronger clause database.
    used = []
    with Minisat22(bootstrap_with=cnf) as check:
        for line in list(proof)+["0"]:
            if line.startswith("d"):
                continue
            numbers = list(map(int,line.split()))
            assert numbers[-1]==0
            c = numbers[:-1]
            ok,_ = check.propagate(assumptions=[-t for t in c])
            if ok:
                raise RuntimeError(("non-RUP addition",c,len(used)))
            used.append(c)
            if not c:
                break
            if not check.add_clause(c,no_return=False):
                # The checker obtained a root unit-propagation conflict.
                used.append([])
                break
    assert used and used[-1]==[]
    return {"RUP":used}

def run(seconds=235):
    start = monotonic()
    print("directory",ROOT,"orders",len(C),"placement orbit sizes",placement_sizes,flush=True)
    total_reps = total_add = total_raw = 0
    for i,pat in enumerate(patterns):
        reps = representatives(pat)
        raw = sum(n for _,n in reps)
        added,ncycles = [],[]
        for j,(a,multiplicity) in enumerate(reps):
            path = ROOT / ("case-%d-%04d.json.gz"%(i,j))
            if path.exists():
                with gzip.open(path,"rt") as f:
                    obj = json.load(f)
                assert obj["a"]==list(a) and obj["orbit"]==multiplicity
            else:
                if monotonic()-start > seconds:
                    print("PAUSE before",i,j,"of",len(reps),"resume using run()",flush=True)
                    return
                cnf,nc,fixed = instance(pat,a)
                obj = dict(a=a,orbit=multiplicity,cycle_clauses=nc,
                           **solve_case(cnf,fixed,pat))
                with gzip.open(path,"wt",compresslevel=2) as f:
                    json.dump(obj,f,separators=(",",":"))
            if "SAT" in obj:
                print("LOCAL COUNTEREXAMPLE",pat,json.dumps(obj["SAT"]),flush=True)
                return
            added.append(len(obj["RUP"]))
            ncycles.append(obj["cycle_clauses"])
        total_reps += len(reps)
        total_add += sum(added)
        total_raw += raw
        print("UNSAT",pat,"incident assignments",raw,"orbits",len(reps),
              "compatible orders range",(min(ncycles),max(ncycles)),
              "checked additions incl. empty",sum(added),flush=True)
    print("ALL VERIFIED: placement orbits",len(patterns),"incident orbits",total_reps,
          "incident assignments before stabilizers",total_raw,
          "RUP additions incl. empty",total_add,flush=True)
''', encoding="ascii")
print("Reusable experiment:", script, flush=True)
import runpy
runpy.run_path(str(script))["run"]()
```
