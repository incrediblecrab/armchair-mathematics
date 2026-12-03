```python
from pathlib import Path
import tempfile, time, shutil

work = Path(tempfile.mkdtemp(prefix="p7c5_rect_", dir=".")).resolve()
print("work:", work, flush=True)
src = r'''
from itertools import combinations
from pathlib import Path
from threading import Timer
import gzip, hashlib, time
import numpy as np
from pysat.solvers import Solver

HOME = Path(__file__).resolve().parent
N = 27

def build(n=N):
    clauses = []
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*c):
        clauses.append(list(c))

    e = {(i,j):var() for i,j in combinations(range(n),2)}
    # D[k,i,j] starts at i with all vertices in [i,j]; F starts at j.
    # Only implications deriving paths are needed, since order 7 is forbidden.
    prev = {}
    for k in range(2,8):
        cur = {}
        for gap in range(k-1,n):
            for i in range(n-gap):
                j = i+gap
                for o in (0,1):
                    q = [e[i,j]]
                    if k > 2:
                        sub = (1,i+1,j) if o == 0 else (0,i,j-1)
                        q.append(-prev[sub])
                    if k < 7:
                        out = cur[o,i,j] = var()
                        q.append(out)
                        if gap >= k:
                            smaller = (0,i,j-1) if o == 0 else (1,i+1,j)
                            add(-cur[smaller],out)
                    add(*q)
        prev = cur

    # H[k,i,j] iff some increasing blue path of exactly k edges joins i,j.
    H = {(1,i,j):x for (i,j),x in e.items()}
    for k in (2,3):
        for i in range(n):
            for j in range(i+k,n):
                h = H[k,i,j] = var()
                witnesses = []
                for t in range(i+k-1,j):
                    u,v = H[k-1,i,t],e[t,j]
                    w = var()
                    add(-w,u); add(-w,v); add(-u,-v,w); add(-w,h)
                    witnesses.append(w)
                add(-h,*witnesses)

    def left(k,v):
        return [H[k,i,v] for i in range(v-k+1)]
    def right(k,v):
        return [H[k,v,j] for j in range(v+k,n)]

    # Truncated totalizer. Every true input count >= t forces output t.
    def thresholds(xs):
        if len(xs) <= 1:
            return [None]+xs
        m = len(xs)//2
        a,b = thresholds(xs[:m]), thresholds(xs[m:])
        z = [None]+[var() for _ in range(min(4,len(xs)))]
        for p in range(len(a)):
            for q in range(len(b)):
                if 1 <= p+q < len(z):
                    add(*([-a[p]] if p else []), *([-b[q]] if q else []), z[p+q])
        for t in range(2,len(z)):
            add(-z[t],z[t-1])
        return z

    for v in range(n):
        for r,s in ((1,3),(2,2),(3,1)):
            ls,rs = left(r,v),right(s,v)
            # These clauses retain full blue-cycle avoidance: split each
            # four-edge increasing path at its r-th vertex after the start.
            for i,u in enumerate(ls):
                for j,w in enumerate(rs,v+s):
                    add(-u,-w,-e[i,j])
            if min(len(ls),len(rs)) >= 3 and max(len(ls),len(rs)) >= 4:
                a,b = thresholds(ls),thresholds(rs)
                if len(a)>4: add(-a[4],-b[3])
                if len(b)>4: add(-a[3],-b[4])

    return nv,clauses,e,H

def branch(H,c,n=N):
    return [[H[2,i,c] for i in range(c-1)],
            [H[3,c,j] for j in range(c+3,n)]]

def digest(f):
    m = hashlib.sha256()
    for cl in f:
        m.update((' '.join(map(str,cl))+' 0\n').encode())
    return m.hexdigest()

def recount(e,model,n=N):
    pos = set(x for x in model if x>0)
    B = np.zeros((n,n),dtype=np.int64)
    for (i,j),x in e.items(): B[i,j] = int(x in pos)
    blue = int((B*np.linalg.matrix_power(B,4)).sum())
    p = (0,6,1,5,2,4,3)
    counts = []
    reds = {(i,j) for (i,j),v in e.items() if v not in pos}
    for path in (p,tuple(6-t for t in p)):
        pairs = [tuple(sorted(t)) for t in zip(path,path[1:])]
        counts.append(sum(all((S[i],S[j]) in reds for i,j in pairs)
                          for S in combinations(range(n),7)))
    bits = ''.join(str(int(B[i,j])) for i,j in combinations(range(n),2))
    return counts+[blue],bits

def attempt(data,c,seconds,name='g4'):
    nv,base,e,H = data
    f = base+branch(H,c)
    start = time.monotonic()
    with Solver(name=name,bootstrap_with=f,with_proof=True) as sl:
        timer = Timer(seconds,sl.interrupt)
        timer.start()
        try:
            ans = sl.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            sl.clear_interrupt()
        print("pivot",c,"status",ans,"seconds",round(time.monotonic()-start,2),
              "conflicts",sl.accum_stats()['conflicts'],flush=True)
        if ans is True:
            cnt,bits = recount(e,sl.get_model())
            print("counts identity, reflection, cycle:",cnt,"bits:",bits,flush=True)
            assert cnt == [0,0,0]
            (HOME/f'c{c}.witness').write_text(bits+'\n')
        elif ans is False:
            proof = sl.get_proof() or []
            if not proof or proof[-1].strip() != '0': proof.append('0')
            dest = HOME/f'c{c}.drup.gz'
            with gzip.open(dest,'wt',compresslevel=1) as out:
                out.writelines(row+'\n' for row in proof)
            print("saved proof",dest.name,"lines",len(proof),"input",digest(f),flush=True)
    return ans

def check(data,c):
    _,base,_,H = data
    f = base+branch(H,c)
    additions = 0
    ended = False
    sha = hashlib.sha256()
    # Ignoring deletions is sound for RUP. Use a separate propagation engine.
    with Solver(name='m22',bootstrap_with=f) as ck, gzip.open(HOME/f'c{c}.drup.gz','rb') as pf:
        for line in pf:
            sha.update(line)
            if line.startswith(b'd'): continue
            row = list(map(int,line.split()))
            assert row and row[-1]==0 and 0 not in row[:-1]
            cl = row[:-1]
            ok,_ = ck.propagate(assumptions=[-x for x in cl])
            if ok: raise RuntimeError(f'not RUP at addition {additions+1}: {cl}')
            additions += 1
            if not cl: ended = True; break
            ck.add_clause(cl)
    assert ended
    print("CHECKED pivot",c,"RUP additions",additions,"proof digest through empty",sha.hexdigest(),flush=True)
'''
(work/"rect.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import rect
data = rect.build()
print("base variables, clauses:", data[0],len(data[1]), "base digest:",rect.digest(data[1]),
      "external checkers:",[(s,shutil.which(s)) for s in ("drat-trim","lrat-check")],flush=True)
print("six-subsets by canonical pivot:",flush=True)
from itertools import combinations
from collections import Counter
cnt = Counter(min(S[2],26-S[3]) for S in combinations(range(27),6))
print(sorted(cnt.items()),"total",sum(cnt.values()),flush=True)
assert set(cnt)==set(range(2,13))
for c in (2,12,3,11,4,10,5,9,6,8,7):
    status = rect.attempt(data,c,17)
    if status is False: rect.check(data,c)
    if status is True: break
```
