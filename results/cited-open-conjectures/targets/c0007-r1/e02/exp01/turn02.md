```python
from itertools import combinations as choose
from random import Random
from time import monotonic
from math import comb
from pysat.solvers import Solver

rng = Random(422)
start = monotonic()

def formula(n, k):
    E = {p:t for t,p in enumerate(choose(range(n), 2), 1)}
    C = [[E[p] for p in choose(A,2)] for A in choose(range(n),k)]
    L = R = E
    top = len(E)
    for s in range(3,7):
        U, V = {}, {}
        for (i,j), b in E.items():
            if j-i+1 < s:
                continue
            for D, T in ((U,[R[h,j] for h in range(i+1,j) if (h,j) in R]),
                         (V,[L[i,h] for h in range(i+1,j) if (i,h) in L])):
                top += 1
                D[i,j] = top
                C += [[-top,b],[-top,*T]]
                C.extend([top,-b,-w] for w in T)
        L,R = U,V
    C.extend([-w] for w in L.values())
    return E,C

def audit(n,k,mask):
    B = {p for t,p in enumerate(choose(range(n),2)) if not (mask >> t & 1)}
    cl = sum(all(p not in B for p in choose(A,2)) for A in choose(range(n),k))
    ap = sum(all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
             for a,b,c,d,e,f in choose(range(n),6))
    return (cl,ap)

def extract(S,E):
    plus = set(S.get_model())
    return sum(1 << (v-1) for v in E.values() if v not in plus)

B12,C12 = formula(12,3)
base = [int("55295ebbc1a0570",16)]
with Solver(name="g4", bootstrap_with=C12) as S:
    for it in range(64):
        S.set_phases([v if rng.randrange(2) else -v for v in B12.values()])
        S.conf_budget(3000)
        if S.solve_limited() is not True:
            continue
        m = extract(S,B12)
        S.add_clause([v if m >> (v-1) & 1 else -v for v in B12.values()])
        if m not in base:
            base.append(m)
assert all(audit(12,3,m)==(0,0) for m in base)
print("independently verified 12-vertex starting blocks:",len(base),flush=True)

E,C = formula(25,5)
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
model = None
stats = {}
with Solver(name="g4", bootstrap_with=C, with_proof=True) as S:
    for it in range(20000):
        if monotonic()-start > 210:
            break
        pos = it%25 if it<25 else rng.randrange(25)
        vertices = [i for i in range(25) if i!=pos]
        left,right = vertices[:12],vertices[12:]
        m1,m2 = (base[0],base[0]) if it<25 else rng.choices(base,k=2)
        assumptions = []
        phase = {p:False for p in E}
        mode = "fixed blocks" if it<25 else rng.choice(
            ["fixed blocks","open center","open vertices","sampled edges","seed neighborhood"])
        free = set()
        if mode=="open center":
            free.update(vertices[12-rng.randrange(1,5):12+rng.randrange(1,5)])
        if mode=="open vertices":
            free.update(rng.sample(vertices,rng.randrange(3,9)))
        if mode=="seed neighborhood":
            bad = [7,14,16,17,19,21]
            free.update(bad)
            free.update(rng.sample([x for x in range(25) if x not in free],rng.randrange(2,10)))
            for p,v in E.items():
                phase[p] = not (seed >> (v-1) & 1)
                if free.isdisjoint(p):
                    assumptions.append(v if phase[p] else -v)
        else:
            keep = rng.uniform(.45,.88) if mode=="sampled edges" else 1
            for A,m in ((left,m1),(right,m2)):
                for (i,j),t in B12.items():
                    p = A[i],A[j]
                    phase[p] = not (m >> (t-1) & 1)
                    if free.isdisjoint(p) and rng.random()<keep:
                        assumptions.append(E[p] if phase[p] else -E[p])
        S.set_phases([v if phase[p] else -v for p,v in E.items()])
        S.conf_budget(12000 if it%10==0 else 3500)
        ans = S.solve_limited(assumptions=assumptions)
        stats[mode,str(ans)] = stats.get((mode,str(ans)),0)+1
        if ans is True:
            model = extract(S,E)
            counts = audit(25,5,model)
            print("25 MODEL",hex(model),"direct counts",counts,"denominators",
                  comb(25,5),comb(25,6),"mode",mode,"iteration",it,flush=True)
            assert counts==(0,0)
            break
print("conditional search outcomes (None = budget, False only for its assumptions):",
      stats, "elapsed",round(monotonic()-start,1),flush=True)

if model is not None:
    E26,C26 = formula(26,5)
    with Solver(name="g4", bootstrap_with=C26, with_proof=True) as S:
        for i in range(1000):
            if monotonic()-start>279:
                break
            pos = rng.randrange(26)
            V = [x for x in range(26) if x!=pos]
            free = set(rng.sample(V,rng.randrange(0,10)))
            A = []
            phases = []
            for (a,b),t in E.items():
                v = E26[V[a],V[b]]
                lit = -v if model >> (t-1)&1 else v
                phases.append(lit)
                if free.isdisjoint((V[a],V[b])):
                    A.append(lit)
            S.set_phases(phases)
            S.conf_budget(25000 if i%10==0 else 5000)
            status = S.solve_limited(assumptions=A if i%10 else [])
            if status is True:
                m = extract(S,E26)
                counts = audit(26,5,m)
                print("26 MODEL",hex(m),"direct counts",counts,"denominators",
                      comb(26,5),comb(26,6),flush=True)
                assert counts==(0,0)
                break
            if status is False and i%10==0:
                print("26 unrestricted UNSAT returned; requires independent proof replay",flush=True)
                break
        else:
            print("26 attempt limit",flush=True)
        print("last 26 status",status,"attempt",i,flush=True)
```
