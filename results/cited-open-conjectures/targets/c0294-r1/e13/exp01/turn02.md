```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="k5charge-"))
print("work directory:", work, flush=True)
src = r'''
from itertools import combinations, product, permutations
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

class Test:
    def __init__(self, lengths, mode):
        self.lengths = tuple(lengths)
        self.mode = mode
        self.n = n = sum(lengths)
        self.pool = pool = IDPool()
        self.cl = cl = []
        self.cycles = cycles = []
        self.s = s = [0]*n
        self.p = p = [0]*n
        k = 0
        for l in lengths:
            C = tuple(range(k,k+l))
            cycles.append(C)
            for i,u in enumerate(C):
                s[u],p[u] = C[(i+1)%l],C[i-1]
            k += l
        self.e = e = {(u,v):pool.id(('a',u,v)) for u in range(n) for v in range(n) if u!=v}
        eq = {(u,v):pool.id(('=',u,v)) for u in range(n) for v in range(u+1,n)}
        same = lambda u,v: eq[min(u,v),max(u,v)]
        color = [[pool.id(('c',u,i)) for i in range(5)] for u in range(n)]
        for u,cu in enumerate(color):
            cl.append(cu)
            cl.extend([-a,-b] for a,b in combinations(cu,2))
            for j in range(1,5):
                cl.append([-cu[j]]+[color[v][j-1] for v in range(u)])
        for j in range(5):
            cl.extend(CardEnc.atmost([cu[j] for cu in color],5,vpool=pool,
                                     encoding=EncType.seqcounter).clauses) if n>5 else None
        for (u,v),z in eq.items():
            a,b = e[u,v],e[v,u]
            cl.extend([[a,b,z],[-a,-b],[-a,-z],[-b,-z]])
            for i in range(5):
                A,B=color[u][i],color[v][i]
                cl.extend([[-A,-B,z],[-z,-A,B],[-z,-B,A]])
        for u in range(n):
            cl.append([e[u,s[u]]])
        for C,D in combinations(cycles,2):
            for u,v in product(C,D):
                cl.append([-e[u,s[v]],-e[v,s[u]]])
            # Insert the two complementary segments of C after two distinct
            # vertices of D. The remaining cycles stay unchanged.
            for x,z in combinations(C,2):
                for y,w in permutations(D,2):
                    cl.append([-e[y,x],-e[p[z],s[y]],-e[w,z],-e[p[x],s[w]]])
        def good(C,D):
            for x,y in product(C,D):
                cl.append([-e[x,y],same(s[x],p[y])])
        def bad(C,D,anchor=False):
            if anchor:
                x,y=C[0],D[0]
                cl.extend([[e[x,y]], [e[s[x],p[y]]]])
            else:
                opts=[]
                for x,y in product(C,D):
                    b=pool.id(('bad',x,y))
                    opts.append(b)
                    cl.extend([[-b,e[x,y]],[-b,e[s[x],p[y]]]])
                cl.append(opts)
        if mode=='bothbad':
            C,D=cycles
            bad(C,D,True)
            bad(D,C)
        elif mode=='bothgood':
            C,D=cycles
            good(C,D)
            good(D,C)
        elif mode=='ring':
            for j,C in enumerate(cycles):
                D = cycles[(j+1)%len(cycles)]
                bad(C,D,j==0)
                good(D,C)  # available once the bothbad pair lemma holds
            for z in product(*cycles):
                cl.append([-e[u,s[z[(i+1)%len(z)]]] for i,u in enumerate(z)])
        else:
            raise ValueError(mode)

def ham(V, arcs):
    def solve(solver):
        while solver.solve():
            m = {a for a in solver.get_model() if a>0}
            succ={u:v for (u,v),a in E.items() if a in m}
            unseen=set(V)
            cs=[]
            while unseen:
                a = next(iter(unseen))
                C=[]
                while a in unseen:
                    unseen.remove(a)
                    C.append(a)
                    a=succ[a]
                cs.append(C)
            if len(cs)==1:
                return cs[0]
            for C in cs:
                solver.add_clause([-E[u,succ[u]] for u in C])
        return None
    E={(u,v):i for i,(u,v) in enumerate(((u,v) for u in V for v in V if (u,v) in arcs),1)}
    clauses=[]
    for u in V:
        for A in ([z for (x,y),z in E.items() if x==u],[z for (x,y),z in E.items() if y==u]):
            clauses.append(A)
            clauses.extend([-a,-b] for a,b in combinations(A,2))
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        return solve(solver)

def run(lengths,mode,budget=150000,maxmodels=500):
    t = Test(lengths,mode)
    start=monotonic()
    blocks=[]
    with Solver(name='g4',bootstrap_with=t.cl) as solver:
        while True:
            solver.conf_budget(budget)
            ok=solver.solve_limited()
            if ok is not True:
                return ('UNSAT' if ok is False else 'BUDGET',len(blocks),
                        solver.accum_stats()['conflicts'],round(monotonic()-start,3)),blocks
            m={i for i in solver.get_model() if i>0}
            arcs={xy for xy,z in t.e.items() if z in m}
            found=False
            for k in range(2,len(lengths)+1):
                for sub in combinations(t.cycles,k):
                    V=sum(sub,())
                    H=ham(V,arcs)
                    if H:
                        assert set(H)==set(V) and len(H)==len(V)
                        E=tuple(zip(H,H[1:]+H[:1]))
                        assert all(uv in arcs for uv in E)
                        solver.add_clause([-t.e[uv] for uv in E])
                        blocks.append(tuple(H))
                        found=True
                if found: break
            if not found:
                return ('WITNESS',len(blocks),sorted(arcs)),blocks
            if len(blocks)>=maxmodels:
                return ('MODEL LIMIT',len(blocks)),blocks
'''
(work/"struct5.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from struct5 import run
from time import monotonic
start=monotonic()
for lengths in [(3,3),(3,7),(4,6),(6,7),(3,22),(8,17),(12,13),(3,3,3),(5,7,9),(8,8,9)]:
    for mode in (('bothgood','bothbad') if len(lengths)==2 else ('ring',)):
        out,blocks=run(lengths,mode,budget=12000,maxmodels=150)
        print(lengths,mode,str(out)[:1200],flush=True)
        if out[0]=='UNSAT':
            (work/(mode+'-'+'-'.join(map(str,lengths))+'.blocks')).write_text(repr(blocks))
        if monotonic()-start>185:
            break
    if monotonic()-start>185:
        break
```
