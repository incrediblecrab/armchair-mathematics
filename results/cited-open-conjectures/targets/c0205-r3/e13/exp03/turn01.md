```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
I = range(9)
F = 511
V = (1 << 18) - 1
C = sum(1 << i for i in (0, 3, 6))
L = F ^ C
bits = [[i for i in I if m >> i & 1] for m in range(512)]
pop = np.array([m.bit_count() for m in range(512)], dtype=np.int16)
heavy = [(i, j) for i in I for j in I
         if i // 3 == j // 3 and (i % 3 == 0 or j % 3 == 0)]
assert len(heavy) == 15

def matching(vertices):
    if not vertices:
        yield ()
    else:
        a, *rest = vertices
        for b in rest:
            for tail in matching([v for v in rest if v != b]):
                yield ((a, b),) + tail

placements = {m for six in combinations(I, 6) for m in matching(six)}
group = []
for pi in permutations(range(3)):
    for swaps in product(range(2), repeat=3):
        group.append(tuple(3*pi[i//3] + (3-i%3 if i%3 and swaps[i//3] else i%3)
                           for i in I))
todo = set(placements)
reps = []
while todo:
    m = min(todo)
    orbit = {tuple(sorted(tuple(sorted((g[i], g[j]))) for i, j in m)) for g in group}
    reps.append((m, len(orbit)))
    todo -= orbit
assert len(reps) == 54 and sum(w for _, w in reps) == len(placements) == 1260

# A half-cut (P,Q) forbids all internal entries P x Q. Use (U_A,W_A)
# in A and (tau(W_B),tau(U_B)) in B, so the same matrix serves both.
hn = [sum(1 << i for i in I if any((i,j) in heavy for j in bits[q]))
      for q in range(512)]
halves = []
for q in range(1, 512):
    for p in range(512):
        if p & q:
            continue
        s = 9 - len(bits[q]) - len(bits[p])
        if not 0 <= s <= 3 or s + len(bits[hn[q]]) < 4:
            continue
        if p and len(bits[q]) > 5:
            continue
        if 8-len(bits[p]) < (4 if q & L else 2):
            continue
        halves.append((p, q, s))
P, Q, S = np.array(halves, dtype=np.int16).T
masks = np.arange(512)
count = np.zeros((512,512), dtype=np.int8)
label = np.full((512,512), -1, dtype=np.int8)
for i,j in heavy:
    crosses = ((masks[:,None] >> j) & (masks[None,:] >> i) & 1).astype(bool)
    count += crosses
    if i % 3 == 0:
        label[crosses] = j
label[count != 1] = -1

blocks = []
for s in range(4):
    x = np.where(S == s)[0]
    y = np.where(S == 3-s)[0]
    for xx in np.array_split(x, max(1, (len(x)+127)//128)):
        a,b = np.nonzero(label[Q[xx,None], Q[y][None,:]] >= 0)
        u,v = xx[a], y[b]
        pp,qq = P[u]&P[v], Q[u]&Q[v]
        pc,qc = pop[P[u]|P[v]], pop[Q[u]|Q[v]]
        e = label[Q[u],Q[v]]
        keep = (((qq == 0) | (pc <= np.where(qq & L, 4, 6))) &
                ((pp == 0) | (qc <= 5)) &
                ((e % 3 != 0) | (u <= v)))
        blocks.append((u[keep].astype(np.int16), v[keep].astype(np.int16),
                       e[keep], np.where(qc[keep] == 5, pp[keep], 0)))
uu,vv,ee,needs_paired = map(np.concatenate, zip(*blocks))
del blocks
print("placements, reps, half-cuts, static cut options:",
      len(placements), len(reps), len(halves), len(ee), flush=True)

def xvar(i,j):
    assert i != j
    return 1+9*i+j

def rectangle(p,q):
    return [xvar(i,j) for i in bits[p] for j in bits[q]]

def exact(k, xs):
    return ([[-a for a in c] for c in combinations(xs,k+1)] +
            [list(c) for c in combinations(xs,len(xs)-k+1)])

def setup(m):
    mate = dict(m)
    mate.update({j:i for i,j in m})
    paired = sum(1 << i for i in mate)
    image = np.array([sum(1 << mate[i] for i in bits[p] if i in mate)
                      for p in range(512)], dtype=np.int16)
    ok = (((P == 0) | (S + pop[P & paired] >= 4)) &
          ((pop[Q] <= 4) | ((P & (F^paired)) == 0)))
    keep = (ok[uu] & ok[vv] & ((image[P[uu]] & P[vv]) == 0) &
            ((needs_paired & (F^paired)) == 0))
    us,vs,es = uu[keep],vv[keep],ee[keep]
    cnf = []
    for i in I:
        cnf += exact(4-int(i in mate), [xvar(i,j) for j in I if j!=i])
        cnf += exact(2 if i%3==0 else 4, [xvar(j,i) for j in I if j!=i])
    # Pure-shore connectivity: no X contained in A may have <=3
    # outside neighbors in either direction. Converse covers B as well.
    for p in range(1,512):
        for rev, external in ((False,int(image[p])), (True,hn[p])):
            k = 3-external.bit_count()
            if k < 0:
                continue
            outside = bits[F^p]
            for t in combinations(outside,min(k,len(outside))):
                q = (F^p) ^ sum(1 << i for i in t)
                cnf.append(rectangle(q,p) if rev else rectangle(p,q))
    active = list(range(82,91))
    top = 91
    cnf.append([top])
    valid = {}
    def permit(h):
        nonlocal top
        p,q,_ = halves[h]
        if not p:
            return 91
        if h not in valid:
            top += 1
            valid[h] = top
            cnf.extend([[-top,-z] for z in rectangle(p,q)])
        return valid[h]
    for j in I:
        groups = defaultdict(set)
        take = es == j
        for a,b in zip(us[take].tolist(), vs[take].tolist()):
            groups[permit(a)].add(permit(b))
        choices = []
        for a,bs in groups.items():
            if 91 in bs:
                choices.append(a)
            elif a == 91:
                choices.extend(bs)
            else:
                top += 1
                choices.append(top)
                cnf.append([-top,a])
                cnf.append([-top,*bs])
        cnf.append([-active[j], *set(choices)])
    return cnf,active,len(es)

dels = [sum(1<<i for i in t) for k in range(4) for t in combinations(range(18),k)]
assert len(dels) == 988

def reach(x, rows, allowed):
    front = seen = 1<<x
    while front:
        nxt = 0
        while front:
            b = front & -front
            nxt |= rows[b.bit_length()-1]
            front ^= b
        front = nxt & allowed & ~seen
        seen |= front
    return seen

def inspect(m, model):
    on = {v for v in model if v>0}
    A = [sum(1<<j for j in I if j!=i and xvar(i,j) in on) for i in I]
    rows = A[:] + [sum(1<<(9+j) for j in I if A[j]>>i & 1) for i in I]
    for i,j in heavy:
        rows[9+i] |= 1<<j
    for i,j in m:
        rows[i] |= 1<<(9+j)
        rows[j] |= 1<<(9+i)
    incoming = [sum(1<<j for j in range(18) if rows[j]>>i & 1) for i in range(18)]
    assert [(r.bit_count(),c.bit_count()) for r,c in zip(rows,incoming)] == [(4,5)]*9+[(5,4)]*9
    cuts = set()
    for s in dels:
        live = V^s
        root = (live & -live).bit_length()-1
        for rev,adj in ((False,rows),(True,incoming)):
            z = reach(root,adj,live)
            if z != live:
                u,w = (live^z,z) if rev else (z,live^z)
                clause = rectangle(u&F,w&F) + rectangle(w>>9,u>>9)
                cuts.add(tuple(sorted(set(clause))))
    if cuts:
        return cuts,None
    cert = {}
    for i,j in heavy:
        src = 9+i
        rows[src] ^= 1<<j
        for s in dels:
            if s & ((1<<src)|(1<<j)):
                continue
            u = reach(src,rows,V^s)
            if not (u>>j & 1):
                w = V ^ (s|u)
                assert [(a,b) for a in range(18) if u>>a&1 for b in range(18)
                        if w>>b&1 and ((rows[a]>>b&1) or (a==src and b==j))] == [(src,j)]
                cert[i,j] = (u,s)
                break
        rows[src] |= 1<<j
    for i,j in heavy:
        assert ((i,j) in cert) == ((j,i) in cert)
    score = sum((3*(j//3),j) in cert for j in I)
    return set(), (score,m,A,cert)

def run(sol, active, minimum, limit):
    # Disable a threshold by using reversible assumptions on a fresh gate.
    gate = sol.nof_vars()+1
    for sub in combinations(active,10-minimum):
        sol.add_clause([-gate,*sub])
    deadline = monotonic()+limit
    separated = 0
    try:
        while monotonic()<deadline:
            timer = Timer(max(0.001,deadline-monotonic()),sol.interrupt)
            timer.start()
            try:
                status = sol.solve_limited(assumptions=[gate],expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sol.clear_interrupt()
            if status is not True:
                return ('UNSAT' if status is False else 'unknown'),None,separated
            cuts,res = inspect(current,sol.get_model())
            if not cuts:
                assert res[0] >= minimum
                return 'SAT',res,separated
            for cut in cuts:
                sol.add_clause(list(cut))
            separated += len(cuts)
        return 'unknown',None,separated
    finally:
        sol.add_clause([-gate])

statuses = {}
scores = Counter()
best = -1
for idx,(current,weight) in enumerate(reps):
    if monotonic()-start > 268:
        break
    cnf,active,nopts = setup(current)
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        st,res,seps = run(sol,active,9,1.3)
        statuses[idx] = st
        if res is None and (idx < 3 or idx % 6 == 0):
            lower = max(1,best)
            for k in sorted({min(8,lower+2),min(8,lower+1),lower},reverse=True):
                if k>8:
                    continue
                st2,res,extra = run(sol,active,k,0.65)
                seps += extra
                if res is not None:
                    break
        if res is not None:
            score,mm,aa,hh = res
            scores[score] += 1
            if score>best:
                best=score
                print("NEW VERIFIED JOINT BEST",score,"/9;",len(hh),"/15; matching",mm,
                      "A row masks",aa,"heavy certificates (tail index,head index):(U,S) masks",
                      hh,flush=True)
        print(idx,current,"weight",weight,"options",nopts,"target9",st,
              "separated",seps,"elapsed",round(monotonic()-start,1),flush=True)
        if best==9:
            break
print("target9 totals",Counter(statuses.values()),"unknown indices",
      [i for i,s in statuses.items() if s=='unknown'],"unrun",len(reps)-len(statuses),
      "verified joint scores",dict(scores),flush=True)
```
