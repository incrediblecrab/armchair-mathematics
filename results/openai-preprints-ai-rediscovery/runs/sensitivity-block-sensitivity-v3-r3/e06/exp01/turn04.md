```python
from fractions import Fraction as Q
from itertools import combinations
from pysat.solvers import Solver

# Probe beyond F=9. Each pattern is a restriction, not a row-symmetry assumption.
# c = odd cycle of minimal pairs, p = path of minimal pairs, t = a minimal triple.
def probe(parts, rad, lo, hi, K):
    n, pins = 0, {0:0}
    for shape,k in parts:
        b=[1<<(n+i) for i in range(k)]
        for u in b:
            pins[u]=0
        if shape=='t':
            for e in combinations(b,2):
                pins[sum(e)]=0
            pins[sum(b)]=1
        else:
            for i in range(k-1):
                pins[b[i]+b[i+1]]=1
            if shape=='c':
                pins[b[0]+b[-1]]=1
        n+=k
    V={sum(1<<j for j in c):i+1 for i,c in enumerate(
       c for d in range(min(rad,n)+1) for c in combinations(range(n),d))}
    with Solver(name='g4') as s:
        for x,y in pins.items():
            s.add_clause([(1 if y else -1)*V[x]])
        for x,v in V.items():
            up=[V[x|1<<j] for j in range(n) if not x>>j&1 and x|1<<j in V]
            dn=[V[x^1<<j] for j in range(n) if x>>j&1]
            for z,ca,cd in [(1,1/hi,Q(1)),(-1,Q(1),lo)]:
                prev=len(up)+1
                for d in range(len(dn)+1):
                    a=max(0,-((cd*d-K)//ca))
                    if a>=prev: continue
                    prev=a
                    for A in combinations(up,a):
                        for D in combinations(dn,d):
                            s.add_clause([-z*v]+[z*w for w in A+D])
        s.conf_budget(12000)
        return {True:'S',False:'U',None:'?'}[s.solve_limited()]

# Only r in [1/(L-1), L-1] needs searching when L>=2:
# outside it, true upper boxes (high r) or the false lower box component
# containing zero (low r) give a separate fractional-packing obstruction.
grid=[Q(6,13),Q(2,3),Q(1),Q(4,3),Q(3,2),Q(2),Q(13,6)]
for parts in [[('c',3)]*3,[('c',3),('p',4)],[('p',6)],
              [('c',3),('p',2),('p',2)],[('p',3)]*3,
              [('c',3),('t',3)],[('c',3)]*2+[('t',3)],
              [('t',3)]*3,[('p',3),('t',3),('t',3)]]:
    print(parts,[(rad,''.join(probe(parts,rad,l,h,Q(19,6))
            for l,h in zip(grid,grid[1:]))) for rad in (3,4)],flush=True)
```
