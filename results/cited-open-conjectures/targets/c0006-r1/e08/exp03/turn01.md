```python
from itertools import combinations
from math import comb
from time import monotonic
from threading import Timer
from hashlib import sha256
import numpy as np
from pysat.solvers import Solver

start = monotonic()
n = 27
V = range(n)
pairs = list(combinations(V, 2))
ii, jj = np.triu_indices(n, 1)
upper = np.triu(np.ones((n, n), dtype=np.int64), 1)
eye = np.eye(n, dtype=np.int64)
rng = np.random.default_rng(41366)

def before(x, axis):
    return np.cumsum(x, axis=axis) - x

def after(x, axis):
    return x.sum(axis=axis, keepdims=True) - np.cumsum(x, axis=axis)

def evaluate(r, gradient=False):
    b = upper - r
    p2 = r @ r
    p3 = p2 @ r
    p5 = p3 @ p2
    left, right = before(b, 0), before(b, 1)
    outer, inner = after(b * left, 1), after(b * right, 0)
    nr, nb = int((p5 * r).sum()), int((b * outer * inner).sum())
    if not gradient:
        return nr, nb
    p = [eye, r, p2, p3, p2 @ p2]
    dr = p5 + sum(p[t].T @ r @ p[4-t].T for t in range(5))
    z, y = before(b * inner, 1), before(b * outer, 0)
    db = outer * inner + z * left + after(z*b, 0) + y * right + after(y*b, 1)
    sign = 1 - 2*r[ii, jj]
    return nr, nb, sign*dr[ii, jj], -sign*db[ii, jj]

# Generate phase hints, never unit clauses, by inserting a five-vertex interval.
bits22 = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
assert len(bits22) == comb(22, 2)
old = np.zeros((22, 22), dtype=np.int64)
old[np.triu_indices(22, 1)] = list(map(int, bits22))
seeds = {}
for t in range(5, 18):
    for cross in (False, True):
        for inside in (-5, 0, None):
            r = np.zeros_like(upper)
            for i,j in pairs:
                if t <= i < j < t+5:
                    r[i,j] = old[i+inside,j+inside] if inside is not None else 0
                elif i < t <= j < t+5:
                    r[i,j] = old[i,j]
                elif t <= i < t+5 <= j:
                    r[i,j] = old[i-5,j-5]
                else:
                    r[i,j] = old[i-5*(i>=t+5), j-5*(j>=t+5)]
                    if cross and t-5 <= i < t and t+5 <= j < t+10:
                        r[i,j] = 1
            seeds[r.tobytes()] = (sum(evaluate(r)), r)
pool = sorted(seeds.values(), key=lambda a:a[0])
best, hint = pool[0][0], pool[0][1].copy()
print("best insertion hint:", evaluate(hint), flush=True)

r = hint.copy()
nr, nb, dr, db = evaluate(r, True)
for k in rng.choice(len(pairs), 20, replace=False):
    i,j = pairs[k]
    r[i,j] ^= 1
    assert evaluate(r) == (nr+dr[k], nb+db[k])
    r[i,j] ^= 1

attempt = 0
while best and monotonic()-start < 30:
    if attempt % 3:
        r = hint.copy()
    else:
        r = pool[int(rng.integers(min(15, len(pool))))][1].copy()
    if attempt:
        kick = rng.choice(len(ii), int(rng.integers(1,8)), replace=False)
        r[ii[kick],jj[kick]] ^= 1
    tabu = np.zeros(len(ii), dtype=int)
    weight = float(rng.choice([0.6, 1., 1.5, 2.]))
    for step in range(550):
        nr, nb, dr, db = evaluate(r, True)
        if nr+nb < best:
            best, hint = nr+nb, r.copy()
            if not best:
                break
        delta = weight*dr + db + rng.random(len(ii))*0.09
        delta[(tabu > step) & (nr+nb+dr+db >= best)] = np.inf
        k = int(delta.argmin())
        r[ii[k],jj[k]] ^= 1
        tabu[k] = step + int(rng.integers(4,16))
    attempt += 1

def serialize(r):
    return ''.join(str(int(r[i,j])) for i,j in pairs)

def certify(r):
    nr = nb = total = 0
    for a,b,c,d,e,f in combinations(V,6):
        total += 1
        nr += int(all((r[a,b],r[b,c],r[c,d],r[d,e],r[e,f],r[a,f])))
        nb += int(not any((r[a,f],r[b,f],r[b,e],r[c,e],r[c,d])))
    assert total == comb(n,6) and (nr,nb) == evaluate(r)
    return nr,nb,total

print("phase hint:", certify(hint), serialize(hint), flush=True)
h2 = hint @ hint
wrapbad = np.zeros_like(hint)
for i,j in pairs:
    wrapbad[i,j] = sum(hint[x,i]*hint[x,j] for x in range(i)) + sum(
        hint[i,x]*hint[j,x] for x in range(j+1,n))
cycles = []
for v in combinations(V,5):
    arcs = list(zip(v,v[1:]))
    i,j = v[0],v[-1]
    if hint[i,j] and all(hint[x,y] for x,y in arcs):
        cost = int(wrapbad[i,j] + sum(h2[x,y] for x,y in arcs))
        cycles.append((cost,v,sum(1<<x for x in v)))
cycles.sort()

def witness_hint(branch):
    bestcost, ans = float("inf"), None
    qs = [c for c in cycles if c[1][-1] < 23]
    for cost,q,mask in qs[:150]:
        need = [0] if branch == "disjoint" else [1<<x for x in q]
        found = {}
        for c,v,m in cycles:
            inter = m & mask
            if inter in need and inter not in found:
                found[inter] = (c,v)
                if len(found)==len(need):
                    break
        if len(found)==len(need):
            val = cost + sum(c for c,v in found.values())
            if val < bestcost:
                bestcost, ans = val, [q]+[found[s][1] for s in need]
            if not val:
                break
    return ans if ans is not None else [()]*(2 if branch=="disjoint" else 6)

def instance(branch):
    C, phase = [], []
    def var(value):
        u = len(phase)+1
        phase.append(u if value else -u)
        return u
    def grid(values):
        return {(i,j):var(values[i,j]) for i,j in pairs}
    E = grid(hint)
    P = grid(h2)
    T = grid(h2 @ hint)
    W = grid(wrapbad)
    b = upper-hint
    L = grid(before(b,0))
    D = grid(before(b,1))
    O = grid(after(b*before(b,0),1))
    I = grid(after(b*before(b,1),0))
    for a,h,j in combinations(V,3):
        C.extend([
            [-E[a,h],-E[h,j],P[a,j]],
            [-P[a,h],-E[h,j],T[a,j]],
            [-P[a,h],-T[h,j],-E[a,j]],
            [-E[a,h],-E[a,j],W[h,j]],
            [-E[a,j],-E[h,j],W[a,h]],
            [E[a,j],L[h,j]],
            [E[a,h],D[a,j]],
            [E[a,j],-L[a,j],O[a,h]],
            [E[h,j],-D[h,j],I[a,j]],
        ])
    for key in pairs:
        C.append([E[key],-O[key],-I[key]])
    guide = witness_hint(branch)
    slots, members = [], []
    for s,target in enumerate(guide):
        stop = 23 if s==0 else n
        positions = []
        for t in range(5):
            row = {v:var(bool(target) and v==target[t]) for v in range(t,stop-4+t)}
            C.append(list(row.values()))
            C.extend([-p,-q] for p,q in combinations(row.values(),2))
            positions.append(row)
        for t in range(5):
            wrap = t==4
            for u,p in positions[t].items():
                for v,q in positions[(t+1)%5].items():
                    if (u<=v if wrap else u>=v):
                        C.append([-p,-q])
                    else:
                        key = (v,u) if wrap else (u,v)
                        C.extend(([-p,-q,E[key]],[-p,-q,-(W if wrap else P)[key]]))
        m = {}
        for v in range(stop):
            m[v] = var(v in target)
            choices = [row[v] for row in positions if v in row]
            C.append([-m[v],*choices])
            C.extend([-p,m[v]] for p in choices)
        slots.append(positions)
        members.append(m)
    for s in range(1,len(slots)):
        for t,row in enumerate(slots[0]):
            for v,p in row.items():
                m = members[s][v]
                C.append([-p,m if branch=="singletons" and t==s-1 else -m])
    return C,phase,E,slots

def digest(C):
    h = sha256()
    for c in C:
        h.update((' '.join(map(str,c))+' 0\n').encode())
    return h.hexdigest()

for branch in ("disjoint","singletons"):
    C,phase,E,slots = instance(branch)
    print(branch, "vars",len(phase),"clauses",len(C),"clause SHA256",digest(C),flush=True)
    with Solver(name='g4', bootstrap_with=C, with_proof=True) as s:
        s.set_phases(phase)
        timer = Timer(min(110., max(1.,275.-(monotonic()-start))), s.interrupt)
        timer.start()
        try:
            status = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(branch,"SAT status",status,s.accum_stats(),flush=True)
        if status is True:
            pos = {p for p in s.get_model() if p>0}
            r = np.zeros_like(upper)
            for key,e in E.items():
                r[key] = e in pos
            selected = [tuple(next(v for v,p in row.items() if p in pos) for row in cycle)
                        for cycle in slots]
            for q in selected:
                assert all(r[min(u,v),max(u,v)] for u,v in zip(q,q[1:]+q[:1]))
                for x in set(V)-set(q):
                    lo = max((u for u in q if u<x),default=q[-1])
                    hi = min((u for u in q if u>x),default=q[0])
                    assert not (r[min(lo,x),max(lo,x)] and r[min(hi,x),max(hi,x)])
            assert selected[0][-1] < 23
            for i,q in enumerate(selected[1:]):
                assert set(q)&set(selected[0]) == (set() if branch=="disjoint" else {selected[0][i]})
            cert = certify(r)
            assert cert[:2] == (0,0)
            print("CERT",branch,cert,serialize(r),
                  "1-based cycles",[[v+1 for v in q] for q in selected],flush=True)
        elif status is False:
            proof = s.get_proof()
            print("proof lines",len(proof),flush=True)
            with Solver(name='m22', bootstrap_with=C) as check:
                h = sha256()
                additions = 0
                for line in proof:
                    if line.startswith('d'):
                        continue
                    cl = list(map(int,line.split()))
                    assert cl.pop()==0
                    ok,_ = check.propagate(assumptions=[-p for p in cl])
                    if ok and (cl or check.solve()):
                        print("RUP check incomplete at",additions,flush=True)
                        break
                    check.add_clause(cl)
                    additions += 1
                    h.update((line+'\n').encode())
                    if not cl:
                        print("CHECKED empty",branch,additions,h.hexdigest(),flush=True)
                        break
                    if monotonic()-start > 280:
                        print("proof check time limit",additions,flush=True)
                        break
```
