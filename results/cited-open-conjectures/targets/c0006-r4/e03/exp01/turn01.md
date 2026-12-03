```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mc5-ap6-ranks-"))
src = r'''
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def formula(n, h):
    p = IDPool()
    edges = list(combinations(range(n), 2))
    E = {ij: p.id(('red', *ij)) for ij in edges}
    C = []
    one = p.id('true')
    C.append([one])
    def add(*ls):
        if one in ls: return
        c = list(dict.fromkeys(l for l in ls if l != -one))
        if not any(-l in c for l in c): C.append(c)
    def v(*key): return p.id(key)

    # P(i,j): some increasing red two-edge path from i to j.
    for i, m, j in combinations(range(n), 3):
        add(-E[i,m], -E[m,j], v('P',i,j))
        if m-i >= 2 and j-m >= 2:
            add(-v('P',i,m), -v('P',m,j), -E[i,j])

    # L(b,f): some blue a-f with a<b. D(c,e): some blue c-d with c<d<e.
    for f in range(n):
        for b in range(1,f):
            add(E[b-1,f], v('L',b,f))
            if b > 1: add(-v('L',b-1,f), v('L',b,f))
    for c in range(n):
        for e in range(c+2,n):
            add(E[c,e-1], v('D',c,e))
            if e > c+2: add(-v('D',c,e-1), v('D',c,e))
    for b in range(1,n):
        for e in range(b+3,n-1):
            o, u = v('outer',b,e), v('inner',b,e)
            add(-v('L',b,e+1), E[b,e+1], o)
            if e+1 < n-1: add(-v('outer',b,e+1), o)
            add(-v('D',b+1,e), E[b+1,e], u)
            if b+1 <= e-3: add(-v('inner',b+1,e), u)
            add(-o, -u, E[b,e])

    # T(j,r) means rank(j)>=r. Red edges increase rank; a chosen
    # predecessor W realizes the reverse inequality rank(j)<=rank(i)+1.
    def T(j,r):
        if r <= 1: return one
        if r > min(j+1,h): return -one
        return v('T',j,r)
    for j in range(n):
        for r in range(2,min(j+1,h)+1):
            add(-T(j,r), T(j,r-1))
        ws = []
        for i in range(j):
            w = v('W',i,j)
            ws.append(w)
            add(-w, E[i,j])
            for r in range(1,min(i+1,h)+1):
                add(-E[i,j], -T(i,r), T(j,r+1))
            for r in range(2,min(j,h-1)+1):
                add(-w, -T(j,r+1), T(i,r))
        add(-T(j,2), *ws)

    # An actual longest path can be marked. A marked vertex at step r
    # has rank exactly r, and four steps of this path force a blue chord.
    S = {r: {j:v('S',r,j) for j in range(r-1,n-h+r)}
         for r in range(1,h+1)}
    for r, row in S.items():
        add(*row.values())
        for j,s in row.items():
            add(-s,T(j,r))
            add(-s,-T(j,r+1))
            if r < h:
                add(-s, *(t for k,t in S[r+1].items() if k>j))
                for k,t in S[r+1].items():
                    if k>j: add(-s,-t,E[j,k])
                    else: add(-s,-t)
            if r+4 <= h:
                for k,t in S[r+4].items():
                    if k>=j+4: add(-s,-t,-E[j,k])
    # Each exact rank is a blue clique, hence has size at most five.
    for r in range(1,h+1):
        xs = []
        for j in range(r-1,n):
            x = v('eq',j,r)
            xs.append(x)
            add(-x,T(j,r))
            add(-x,-T(j,r+1))
            add(-T(j,r),T(j,r+1),x)
        if len(xs)>5:
            C.extend(CardEnc.atmost(xs,5,vpool=p,encoding=EncType.seqcounter).clauses)
    return C,E

def certificate(n, mask):
    edges = list(combinations(range(n),2))
    R = {e for t,e in enumerate(edges) if mask >> t & 1}
    red = sum(all(e in R for e in ((a,b),(b,c),(c,d),(d,f),(a,f)))
              for a,b,c,d,f in combinations(range(n),5))
    blue = sum(all(e not in R for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
               for a,b,c,d,e,f in combinations(range(n),6))
    ranks = []
    for j in range(n):
        ranks.append(1+max((ranks[i] for i in range(j) if (i,j) in R),default=0))
    return red,blue,ranks

def rup(C, proof):
    # Keeping deleted clauses only strengthens the propagation database.
    count = 0
    with Solver(name='m22', bootstrap_with=C) as ck:
        for line in proof:
            if line.startswith('d'): continue
            terms = list(map(int,line.split()))
            if not terms or terms[-1] != 0: raise ValueError(line)
            c = terms[:-1]
            ok,_ = ck.propagate(assumptions=[-l for l in c])
            if ok: return False,count
            count += 1
            if not c: return True,count
            ck.add_clause(c)
        return not ck.propagate()[0],count

def run(n,h,budget,folder=None):
    C,E = formula(n,h)
    t = monotonic()
    with Solver(name='g4', bootstrap_with=C, with_proof=True) as s:
        s.conf_budget(budget)
        ans = s.solve_limited()
        stats = s.accum_stats()
        if ans is True:
            pos = set(s.get_model())
            mask = sum(1<<t for t,e in enumerate(E) if E[e] in pos)
            red,blue,ranks = certificate(n,mask)
            print('SAT',n,h,hex(mask),'MC5',red,'AP6',blue,'ranks',ranks,flush=True)
            assert red==blue==0 and max(ranks)==h
        elif ans is False:
            proof = s.get_proof() or []
            ok,steps = rup(C,proof)
            data = ('\n'.join(proof)+'\n').encode()
            if folder is not None:
                import gzip
                (folder / f'h{h}.drup.gz').write_bytes(gzip.compress(data))
            print('UNSAT',h,'RUP',ok,'additions',steps,'proof-sha256',
                  sha256(data).hexdigest(),flush=True)
        else:
            print('UNKNOWN',h,'conflicts',stats['conflicts'],flush=True)
    return ans
'''
(work / "search.py").write_text(src)
ns = {}
exec(src, ns)
print("workspace", work, flush=True)

mask22 = int("154e3c507c7f0fc1fe1ff8ff83ff87ff82fffd7ffefffa0bfff1fff40", 16)
red, blue, ranks = ns["certificate"](22, mask22)
assert (red, blue) == (0, 0)
C,E = ns["formula"](22,max(ranks))
from pysat.solvers import Solver
with Solver(name="m22", bootstrap_with=C) as s:
    assert s.solve(assumptions=[v if mask22 >> t & 1 else -v
                                for t,v in enumerate(E.values())])
print("22-vertex control:",red,blue,"h",max(ranks),flush=True)

for h in range(6,24):
    if ns["run"](23,h,5000,work) is True:
        break
```
