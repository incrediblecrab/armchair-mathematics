```python
from itertools import combinations, permutations, product
from random import Random
from time import monotonic
from pysat.solvers import Minisat22

# A chord stays on one parity track. In track coordinates its span is
# 2 or 3. Moving a cut one site toggles the crossing-count parity of
# just that site's track. Thus among four consecutive cuts exactly one
# has odd counts on both tracks; cuts 20 sites later retain this type.
H = [((-3,0),), ((-2,0),), ((-2,1),), ((-1,1),), ((-1,2),),
     ((-3,0),(-2,1),(-1,2))]
def paths(f, w=()):
    if len(w) == 10:
        yield H.index(f), w
        return
    ends = {v:u for u,v in f}
    for s in ((ends[0],) if 0 in ends else (2,3)):
        if s > 0 and s in ends:
            continue
        g = f + (((0,s),) if s > 0 else ())
        yield from paths(tuple((u-1,v-1) for u,v in g if v>0), w+(2*s,))
half = [(i,j,w) for i in range(6) for j,w in paths(H[i])]
states = list(product(range(6), repeat=2))
edges = {a: [(2*u+t,2*v+t) for t,h in enumerate(a) for u,v in H[h]]
         for a in states}
loc = {a: sorted({-1,0}.union(*(set(e) for e in edges[a]))) for a in states}
blocks = [((a,b),(c,d),tuple(x for pair in zip(v,w) for x in pair))
          for a,c,v in half for b,d,w in half]
assert len(half)==86 and len(blocks)==7396
Random(1204).shuffle(blocks)
print('track paths by initial/final shape:',
      [[sum((a,c)==(i,j) for a,c,_ in half) for j in range(6)] for i in range(6)],
      flush=True)

def row(sol,top):
    r = tuple(range(top[0]+1,top[0]+5))
    top[0] += 4
    sol.add_clause(r)
    for x,y in combinations(r,2):
        sol.add_clause([-x,-y])
    return r
rain = list(permutations(range(4),3))
def vertex(sol,V,i,s,guard=()):
    A,B,C,D = [V[j] for j in (i,i-1,i+1,i+s)]
    for E in (B,C,D):
        for x,y in zip(A,E):
            sol.add_clause([*guard,-x,-y])
    for x,y,z in zip(B,C,D):
        sol.add_clause([*guard,-x,-y,-z])
    for x,y,z in rain:
        sol.add_clause([*guard,-B[x],-C[y],-D[z]])

def synth(level,seconds):
    start = monotonic()
    def key(a,j):
        t = j%2
        if level == 0: return (j,)
        if level == 1: return (j,a[t])
        if level == 2: return (j,a[t],a[1-t]==5)
        return (j,*a)
    with Minisat22() as m, Minisat22() as o:
        mt,ot = [0],[0]
        M = {}
        for a in states:
            for j in loc[a]:
                k = key(a,j)
                if k not in M:
                    M[k] = row(m,mt)
        def pin(a,j): return M[key(a,j)]
        for a in states:
            m.add_clause([pin(a,-1)[0]])
            m.add_clause([pin(a,0)[1]])
            for u,v in edges[a]+[(u,u+1) for u in loc[a] if u+1 in loc[a]]:
                for x,y in zip(pin(a,u),pin(a,v)):
                    m.add_clause([-x,-y])
        O = {j:row(o,ot) for j in range(-6,26)}
        switch = {}
        for i in range(20):
            for s in (4,-4,6,-6):
                ot[0] += 1
                switch[i,s] = ot[0]
                vertex(o,O,i,s,(-ot[0],))
        used = set()
        for it in range(400):
            if monotonic()-start > seconds:
                print('budget',level,it,len(used),flush=True)
                return False
            m.conf_budget(60000)
            sat = m.solve_limited()
            if sat is not True:
                print('level',level,'UNSAT' if sat is False else 'conflict budget',
                      'training blocks',len(used),flush=True)
                return False
            pos = {x for x in m.get_model() if x>0}
            col = {k:next(i for i,x in enumerate(r) if x in pos) for k,r in M.items()}
            left = {a:[O[j][col[key(a,j)]] for j in loc[a]] for a in states}
            right = {a:[O[20+j][col[key(a,j)]] for j in loc[a]] for a in states}
            bad = 0
            for z,(a,b,d) in enumerate(blocks):
                if z in used:
                    continue
                if o.solve(assumptions=left[a]+right[b]+[switch[i,s] for i,s in enumerate(d)]):
                    continue
                used.add(z)
                V = {j:pin(a,j) for j in loc[a]}
                V.update((20+j,pin(b,j)) for j in loc[b])
                for i in range(20):
                    if i not in V:
                        V[i] = row(m,mt)
                for i,s in enumerate(d):
                    vertex(m,V,i,s)
                bad += 1
                if bad == 8:
                    break
            if not bad:
                print('CERTIFIED level',level,'training',len(used),'blocks',len(blocks),
                      'independent pins',len(M),flush=True)
                for a in range(6):
                    print([ ''.join(str(col[key((a,b),j)]) for j in loc[a,b])
                            for b in range(6)],flush=True)
                if level==0:
                    print('fixed cut word', ''.join(str(col[j,]) for j in range(-6,6)),flush=True)
                return True
for level,seconds in enumerate((40,60,55,80)):
    if synth(level,seconds):
        break
```
