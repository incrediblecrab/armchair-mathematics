```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc8-ap5-cut-"))
print("WORK", work, flush=True)
src = r'''
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from threading import Timer
import math, random, time
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N = 30
V = range(N)
pairs = list(combinations(V, 2))
pool = IDPool()
B = {p:pool.id(('blue', *p)) for p in pairs}
def edge(i,j):
    return B[min(i,j), max(i,j)]
base = []
def or_gate(x, a, b):
    base.extend([[-a,x], [-b,x], [-x,a,b]])

# pre[i,j], suf[i,j]: some blue left neighbour of j is <=i, >=i.
pre, suf = {}, {}
for j in range(1,N):
    for i in range(j):
        if i == 0:
            pre[i,j] = B[i,j]
        else:
            pre[i,j] = pool.id(('pre',i,j))
            or_gate(pre[i,j], pre[i-1,j], B[i,j])
    for i in reversed(range(j)):
        if i == j-1:
            suf[i,j] = B[i,j]
        else:
            suf[i,j] = pool.id(('suf',i,j))
            or_gate(suf[i,j], suf[i+1,j], B[i,j])

# q[i,j] means j <= t_i; t_i=i and t_i=29 are both allowed.
q = {p:pool.id(('cut',*p)) for p in pairs}
for i,j in pairs:
    x = B[i,j]
    if j+1 < N:
        base.append([-q[i,j+1], q[i,j]])
    if i > 0:
        base.append([-x,-pre[i-1,j],q[i,j]])
    if i+1 < j and j+1 < N:
        base.append([-x,-suf[i+1,j],-q[i,j+1]])
    if 0 < i < j-1:
        # Fill every permitted strictly interior edge at equality.
        base.append([-pre[i-1,j],-suf[i+1,j],-q[i,j],x]
                    + ([q[i,j+1]] if j+1 < N else []))

for i in V:
    base.extend(CardEnc.atleast([edge(i,j) for j in V if i!=j],
                 bound=5, vpool=pool, encoding=EncType.seqcounter).clauses)

def cycle_clause(vs):
    return [edge(vs[t-1],vs[t]) for t in range(8)]

# Exact number of increasing red cycles; sample distinct violated clauses
# using integer path counts rather than enumerating millions of tuples per model.
def separate(blue, seed, limit=120):
    rng = random.Random(seed)
    R = [[i!=j and edge(i,j) not in blue for j in V] for i in V]
    @lru_cache(None)
    def ways(a,i,left):
        if left==0:
            return int(R[i][a])
        return sum(ways(a,j,left-1) for j in range(i+1,N-left+1) if R[i][j])
    roots = [ways(a,a,7) for a in V]
    total = sum(roots)
    def unrank(z):
        for a,w in enumerate(roots):
            if z<w: break
            z-=w
        vs = [a]
        for left in range(7,0,-1):
            for j in range(vs[-1]+1,N-left+1):
                if not R[vs[-1]][j]: continue
                w = ways(a,j,left-1)
                if z<w:
                    vs.append(j)
                    break
                z-=w
            else:
                raise AssertionError("unrank")
        return vs
    return total, [cycle_clause(unrank(z)) for z in rng.sample(range(total),min(total,limit))]

def direct(blue):
    mask = sum(1<<p for p,ij in enumerate(pairs) if B[ij] not in blue)
    red = sum(all(e not in blue for e in cycle_clause(s)) for s in combinations(V,8))
    ap = sum(all(e in blue for e in (B[a,e],B[b,e],B[b,d],B[c,d]))
             for a,b,c,d,e in combinations(V,5))
    print("INDEPENDENT CERTIFICATE red-mask",hex(mask),"MC8",red,"of",math.comb(N,8),
          "AP5",ap,"of",math.comb(N,5),flush=True)
    assert (red,ap)==(0,0)

# Two complementary clockwise paths of four red edges make precisely MC8.
# One-sided flags suffice: all actual paths force their flags, and assigning
# only the actual paths is a valid assignment whenever no cycle exists.
paths = []
P = {}
for h in range(1,5):
    for i in V:
        for d in range(h,N-(8-h)+1):
            j = (i+d)%N
            if h == 1:
                P[h,i,d] = -edge(i,j)
            else:
                y = P[h,i,d] = pool.id(('path',h,i,d))
                for u in range(h-1,d):
                    paths.append([-P[h-1,i,u], edge((i+u)%N,j), y])
for i,j in pairs:
    if 4<=j-i<=N-4:
        paths.append([-P[4,i,j-i],-P[4,j,N-j+i]])

def timed_solve(s,seconds):
    t = Timer(seconds,s.interrupt)
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

if __name__ == '__main__':
    directory = Path(__file__).parent
    band = {B[i,j] for i,j in pairs if j-i<=3}
    nbad, cuts = separate(band,0)
    print("band-3 calibration:",nbad,"red cycles;",len(band),"blue edges",
          "min degree",min(sum(edge(i,j) in band for j in V if i!=j) for i in V),
          flush=True)
    print("base clauses",len(base),"path accelerator clauses",len(paths),flush=True)
    phases = [e if e in band else -e for e in B.values()]
    start = time.monotonic()
    best = None
    with Solver(name='g4',bootstrap_with=base+cuts) as s:
        for it in range(160):
            if time.monotonic()-start>39: break
            s.set_phases(phases)
            ans = timed_solve(s, min(5,max(0.1,40-(time.monotonic()-start))))
            if ans is not True:
                print("separation model search",ans,"at round",it,flush=True)
                break
            blue = set(s.get_model()) & set(B.values())
            nbad, new = separate(blue,it+1)
            if best is None or nbad<best:
                best = nbad
                print("round",it,"best MC8",best,"blue edges",len(blue),flush=True)
                mask = sum(1<<p for p,ij in enumerate(pairs) if B[ij] not in blue)
                (directory/'best.mask').write_text(hex(mask))
            if not nbad:
                direct(blue)
                raise SystemExit
            cuts.extend(new)
            for c in new: s.add_clause(c)
    CNF(from_clauses=cuts).to_file(str(directory/'separated.cnf'))
    print("explicit cycle clauses",len(cuts),flush=True)
    for r,budget in [(2,45),(1,50),(0,135)]:
        units = [[B[i,j]] for i,j in pairs if j-i<=r]
        f = base+cuts+paths+units
        with Solver(name='g4',bootstrap_with=f,with_proof=True) as s:
            s.set_phases(phases)
            ans = timed_solve(s,budget)
            print("fixed blue spans <=",r, "status",ans,
                  "conflicts",s.accum_stats()['conflicts'],flush=True)
            if ans is True:
                direct(set(s.get_model()) & set(B.values()))
                break
            if ans is False:
                CNF(from_clauses=f).to_file(str(directory/f'r{r}.cnf'))
                proof = s.get_proof()
                (directory/f'r{r}.drup').write_text('\n'.join(proof)+'\n')
                print("retained proof lines",len(proof),"for r",r,flush=True)
'''
script = work / "experiment.py"
script.write_text(src)
exec(compile(src, str(script), "exec"), {"__name__":"__main__", "__file__":str(script)})
```
