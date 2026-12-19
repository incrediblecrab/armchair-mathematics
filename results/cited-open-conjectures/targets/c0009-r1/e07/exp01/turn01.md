```python
from pathlib import Path
import tempfile, sys, shutil

work = Path(tempfile.mkdtemp(prefix="p9c3_root5_", dir=".")).resolve()
print("Artifacts:", work, flush=True)
src = r'''
from itertools import combinations, permutations
from pathlib import Path
from threading import Timer
from time import monotonic
import gzip, hashlib, json
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

D = Path(__file__).resolve().parent
V = range(20)
pairs = list(combinations(V, 2))
patterns = [(0,) + p for p in permutations(range(1,5)) if p[0] < p[-1]]
assert len(patterns) == 12
def cycle_edges(p):
    return {tuple(sorted((p[i-1],p[i]))) for i in range(5)}

def instance(case, excluded=()):
    pool = IDPool()
    edge = {ij: pool.id(('e',ij)) for ij in pairs}
    def e(i,j): return edge[min(i,j), max(i,j)]
    F = [[-e(i,j),-e(j,k),-e(i,k)] for i,j,k in combinations(V,3)]
    for i in V:
        F.extend(CardEnc.atmost([e(i,j) for j in V if j!=i],
                                8, vpool=pool, encoding=EncType.seqcounter).clauses)

    # L(i,j,k): a red inward-alternating path on k vertices starting
    # at its least vertex i, with all vertices in [i,j]. R starts at j.
    # Only implications from actual paths to flags are needed.
    for width in range(1,20):
        for i in range(20-width):
            j = i+width
            for k in range(2,min(9,width+1)+1):
                for side in (0,1):
                    head = [] if k==9 else [pool.id((side,i,j,k))]
                    if width>=k and k<9:
                        old = (side,i,j-1,k) if side==0 else (side,i+1,j,k)
                        F.append([-pool.id(old)] + head)
                    # For k=9, enumerate the actual two extrema; no flag.
                    if k==2:
                        F.append([e(i,j)] + head)
                    else:
                        tail = (1,i+1,j,k-1) if side==0 else (0,i,j-1,k-1)
                        F.append([e(i,j),-pool.id(tail)] + head)
                    if 2<k<9:
                        F.append([-head[0],pool.id((side,i,j,k-1))])

    # Redundant direct clauses for short spans, without auxiliary flags.
    zig = (0,8,1,7,2,6,3,5,4)
    for s in combinations(V,9):
        if s[-1]-s[0] > 11: continue
        for t in (s,s[::-1]):
            F.append([e(t[a],t[b]) for a,b in zip(zig,zig[1:])])

    # Maximal triangle-free extensions preserve every already blue cycle.
    # In particular each nonneighbor of 0 has a common neighbor with 0.
    for j in range(1,20):
        w = []
        for h in range(1,20):
            if h==j: continue
            z = pool.id(('w',j,h))
            F.extend([[-z,e(0,h)],[-z,e(j,h)]])
            w.append(z)
        F.append([e(0,j)] + w)

    # Select four increasing host vertices; no gaps are prescribed.
    dom = {r: range(r,r+16) for r in range(1,5)}
    def x(r,v): return pool.id(('x',r,v))
    for r in dom:
        row = [x(r,v) for v in dom[r]]
        F.append(row)
        F.extend([[-a,-b] for a,b in combinations(row,2)])
        if r>1:
            for a in dom[r-1]:
                for b in dom[r]:
                    if a>=b: F.append([-x(r-1,a),-x(r,b)])
    cyc = cycle_edges(patterns[case])
    for r,s in combinations(range(5),2):
        sign = 1 if (r,s) in cyc else -1
        for a in ([0] if r==0 else dom[r]):
            for b in dom[s]:
                if a<b:
                    F.append(([] if r==0 else [-x(r,a)]) + [-x(s,b), sign*e(a,b)])
    for oldcase in excluded:
        ce = sorted(cycle_edges(patterns[oldcase]))
        for tail in combinations(range(1,20),4):
            t = (0,)+tail
            F.append([-e(t[a],t[b]) for a,b in ce])
    return F,edge,pool.top

def recount(blue):
    B = set(map(tuple,blue))
    def isblue(a,b): return (min(a,b),max(a,b)) in B
    hits = [0,0]
    ns = nt = tri = 0
    for s in combinations(V,9):
        ns += 1
        for h,seq in enumerate((s,s[::-1])):
            a,b = 0,8
            order = []
            while a<=b:
                order.append(seq[a])
                if a!=b: order.append(seq[b])
                a+=1; b-=1
            hits[h] += all(not isblue(u,v) for u,v in zip(order,order[1:]))
    for i,j,k in combinations(V,3):
        nt+=1
        tri+=isblue(i,j) and isblue(j,k) and isblue(i,k)
    assert (ns,nt)==(167960,1140)
    return ns,nt,*hits,tri

def run(case,seconds,excluded=(),name='g4'):
    F,edge,nv = instance(case,excluded)
    t = monotonic()
    with Solver(name=name,bootstrap_with=F,with_proof=True) as S:
        alarm = Timer(seconds,S.interrupt)
        alarm.daemon = True
        alarm.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            alarm.cancel()
            alarm.join()
        print(case,patterns[case],"vars/clauses",nv,len(F),"status",ans,
              "conflicts",S.accum_stats()['conflicts'],"sec",round(monotonic()-t,2),flush=True)
        if ans is True:
            pos = set(S.get_model())
            blue = [ij for ij in pairs if edge[ij] in pos]
            counts = recount(blue)
            print("BLUE",blue,"(nine-subsets, triples, direct, reflected, triangles)",counts,flush=True)
            assert counts[2:]==(0,0,0)
            (D/'witness.json').write_text(json.dumps(blue))
        if ans is False:
            proof = S.get_proof()
            with gzip.open(D/f'case{case}.drup.gz','wt') as f:
                for line in proof: f.write(line+'\n')
            (D/f'case{case}.json').write_text(json.dumps(dict(excluded=list(excluded),solver=name)))
            print("proof lines",len(proof),flush=True)
    return ans

def check(case):
    meta = json.loads((D/f'case{case}.json').read_text())
    F,_,_ = instance(case,meta['excluded'])
    nadd = 0
    empty = False
    sha = hashlib.sha256()
    with Solver(name='m22',bootstrap_with=F) as S, gzip.open(D/f'case{case}.drup.gz','rb') as f:
        for i,raw in enumerate(f,1):
            sha.update(raw)
            line = raw.split()
            if not line or line[0]==b'd': continue
            vals = list(map(int,line))
            assert vals[-1]==0 and 0 not in vals[:-1]
            c = vals[:-1]
            if S.propagate(assumptions=[-x for x in c])[0]:
                raise ValueError(f'not RUP at case {case}, proof line {i}: {c}')
            S.add_clause(c)
            nadd+=1
            if not c: empty=True
        if not empty:
            assert not S.propagate()[0], 'no final contradiction'
    print("RUP verified",case,nadd,sha.hexdigest(),flush=True)
    return nadd

if __name__=='__main__':
    done=[]
    for case in range(12):
        ans=run(case,17,done)
        if ans is True: break
        if ans is False: done.append(case)
    print("UNSAT cases pending proof check:",done,flush=True)
'''
(work/"search.py").write_text(src)
print("External proof checker:", shutil.which("drat-trim"), flush=True)
exec(compile(src,str(work/"search.py"),"exec"),
     {"__name__":"__main__","__file__":str(work/"search.py")})
```
