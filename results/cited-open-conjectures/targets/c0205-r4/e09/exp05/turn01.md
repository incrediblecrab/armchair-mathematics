```python
from itertools import combinations
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

P = tuple(range(8))
Q = tuple(range(8, 16))
V = set(P + Q)
H = {(8+i,j) for i in (0,3) for j in (i,i+1,i+2)}
H |= {(8+j,i) for i in (0,3) for j in (i+1,i+2)}
H.add((14,6))
plant = {
    (9,0): ({9,12,13}, {3,15}),
    (11,4): (V-{4,1,2,8,7}, {8,7})
}
assert len(H) == 11
edges = sorted(H-plant.keys())
pool = IDPool()
arc = {(i,j):pool.id(('a',i,j)) for i in V for j in V
       if i != j and (i in P or j in Q or (i,j) in H)}
F = [[arc[e]] for e in sorted(H)]
def exact(lits, n):
    return CardEnc.equals(lits=list(lits), bound=n, vpool=pool,
                          encoding=EncType.seqcounter).clauses

for i in sorted(V):
    F.extend(exact((a for (u,v),a in arc.items() if u==i), 3 if i in P else 4))
    F.extend(exact((a for (u,v),a in arc.items() if v==i), 4 if i in P else 3))
light = {(i,j):arc[i,j] for i in P for j in Q}
F.extend(exact(light.values(), 3))
for shore in ([light[i,j] for j in Q] for i in P):
    F.extend([-a,-b] for a,b in combinations(shore,2))
for shore in ([light[i,j] for i in P] for j in Q):
    F.extend([-a,-b] for a,b in combinations(shore,2))
for e,(X,S) in plant.items():
    Y = V-X-S
    assert {f for f in H if f[0] in X and f[1] in Y} == {e}
    F.extend([-a] for (i,j),a in arc.items() if i in X and j in Y and (i,j)!=e)

base = len(F)
act, lab = {}, {}
for e in edges:
    act[e] = pool.id(('use',e))
    for i in sorted(V):
        x,s,y = (pool.id((e,i,b)) for b in 'xsy')
        lab[e,i,'x'],lab[e,i,'s'],lab[e,i,'y'] = x,s,y
        F.extend(([x,s,y],[-x,-s],[-s,-y],[-x,-y]))
    F.extend(exact([lab[e,i,'s'] for i in sorted(V)],2))
    F.extend(([lab[e,e[0],'x']], [lab[e,e[1],'y']]))
    F.extend([-act[e],-a,-lab[e,i,'x'],-lab[e,j,'y']]
             for (i,j),a in arc.items() if (i,j)!=e)

def label(e,i,b):
    if e not in plant:
        return lab[e,i,b]
    X,S = plant[e]
    return i in {'x':X, 's':S, 'y':V-X-S}[b]

packing = []
for e,f in combinations(sorted(H),2):
    b = 'x' if e[1]==f[1] else 'y' if e[0]==f[0] else None
    if b is None:
        continue
    for i in sorted(V):
        pair = [label(e,i,b),label(f,i,b)]
        if any(t is False for t in pair):
            continue
        packing.append([-act[g] for g in (e,f) if g in act] +
                       [-t for t in pair if t is not True])

def name(i):
    return ('p' if i < 8 else 'q') + str(i%8)
def en(e):
    return name(e[0])+'>'+name(e[1])
def model_arcs(t):
    m = {a for a in t.get_model() if a>0}
    return {f for f,a in arc.items() if a in m}
def check_cuts(t,A):
    m = set(t.get_model())
    cuts = {}
    for e in H:
        if e in plant:
            X,S = plant[e]
        else:
            X = {i for i in V if lab[e,i,'x'] in m}
            S = {i for i in V if lab[e,i,'s'] in m}
        Y = V-X-S
        assert len(S)==2 and not X&S and {f for f in A if f[0] in X and f[1] in Y}=={e}
        cuts[e] = (sorted(X),sorted(S))
    return cuts
def failing_cuts(A):
    adj = [{j for u,j in A if u==i} for i in range(16)]
    rev = [{u for u,j in A if j==i} for i in range(16)]
    bad = []
    for k in range(3):
        for rem in combinations(range(16),k):
            live = V-set(rem)
            for forward,T in ((True,adj),(False,rev)):
                reached = {min(live)}
                todo = list(reached)
                while todo:
                    new = (T[todo.pop()] & live) - reached
                    reached.update(new)
                    todo.extend(new)
                if reached != live:
                    X,Y = (reached,live-reached) if forward else (live-reached,reached)
                    bad.append((X,Y))
                    break
    return bad
def witness_core(t):
    core = [e for e in edges if act[e] in set(t.get_core() or [])]
    for e in list(core):
        rest = [f for f in core if f!=e]
        if not t.solve(assumptions=[act[f] for f in rest]):
            core = rest
    return list(map(en,core))

with Solver(name='g4', bootstrap_with=F[:base]) as t:
    assert t.solve()
    forced = sorted(en(f) for f,a in arc.items() if f not in H and not t.solve(assumptions=[-a]))
    print('Two planted cuts + both degree tables + matching: SAT; forced nonheavy arcs:',forced, flush=True)

all_on = [act[e] for e in edges]
for packed in (False,True):
    with Solver(name='g4', bootstrap_with=F+(packing if packed else [])) as t:
        sat = t.solve(assumptions=all_on)
        print('All nine cuts jointly, packing =',packed,':','SAT' if sat else 'UNSAT',flush=True)
        if not sat:
            print('Degree-feasible joint cut choices in this encoding: 0. Inclusion-minimal additional cut core:',
                  witness_core(t), flush=True)
            break
        A = model_arcs(t)
        check_cuts(t,A)
        bad = failing_cuts(A)
        print('First completion passes',137-len(bad),'of 137 deletions.',flush=True)
        if not packed and bad:
            continue
        rounds = 0
        while bad:
            for X,Y in bad:
                t.add_clause([a for (i,j),a in arc.items() if i in X and j in Y])
            rounds += 1
            if not t.solve(assumptions=all_on):
                print('All completions excluded after',rounds,'connectivity separation rounds.',flush=True)
                break
            A = model_arcs(t)
            bad = failing_cuts(A)
        else:
            cuts = check_cuts(t,A)
            assert all(failing_cuts(A-{e}) for e in A)
            print('COUNTEREXAMPLE: p0..p7=0..7, q0..q7=8..15; out-neighbor masks:',
                  [sum(1<<j for i,j in A if i==u) for u in range(16)])
            print('Heavy certificates (X,S):', {en(e):cuts[e] for e in sorted(H)})
            print('Deletion checks passed: 137; critical arcs:',len(A))
            break
```
