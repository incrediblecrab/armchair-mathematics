```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from time import monotonic
from mmap import mmap, ACCESS_READ
import os
from pysat.solvers import Cadical195, Minisat22

start = monotonic()
V = range(28)
pairs = list(combinations(V, 2))
E = {p: j for j, p in enumerate(pairs, 1)}
L = list(combinations(range(7), 2))
R = [(27-b, 27-a) for a, b in L]
order = (0, 8, 1, 7, 2, 6, 3, 5, 4)

def edge(a, b):
    return E[min(a, b), max(a, b)]

cycles = [(-E[a,b], -E[b,c], -E[c,d], -E[a,d])
          for a,b,c,d in combinations(V, 4)]
direct = []
for k in (6, 7):
    for inner in combinations(range(7), k):
        for outer in combinations(range(7,28), 9-k):
            s = inner + outer
            for t in (s, tuple(27-j for j in reversed(s))):
                for a in (t, t[::-1]):
                    q = [a[j] for j in order]
                    direct.append(tuple(edge(x,y) for x,y in zip(q,q[1:])))

# A directed edge (u,v) can be followed by exactly the edges (v,w)
# with w strictly between u and v. Eight active nodes of this DAG are
# precisely a red target; either orientation of its first edge is allowed.
nodes = sorted(((u,v) for u in V for v in V if u != v),
               key=lambda p: (abs(p[1]-p[0]), p))
child = {(u,v): [(v,w) for w in range(min(u,v)+1, max(u,v))]
         for u,v in nodes}
eid = {p: edge(*p) for p in nodes}
TOP = 10**8

def instance(second):
    # All five subcases together are exactly branch 16. No additional
    # right-hand edge is fixed, including the reflection of left[16].
    units = [E[L[16]], *(-E[p] for j in range(16) for p in (L[j],R[j]))]
    units += [-E[L[j]] for j in range(17, second)]
    if second < 21:
        units += [E[L[second]]]
    fixed = set(units)
    cs = set()
    nv = len(E)

    def add(*c, width=100):
        if TOP in c or any(x in fixed for x in c):
            return
        s = tuple(sorted(x for x in c if x != -TOP and -x not in fixed))
        if len(s) <= width:
            cs.add(s)

    for c in cycles:
        add(*c)
    for c in direct:
        add(*c, width=5)

    # Eliminate every fixed-red DAG node exactly. front[p][q] is the
    # longest fixed-red bridge between p and its next unfixed node q.
    front, suffix, possible = {}, {}, {}
    for p in nodes:
        ch = [q for q in child[p] if eid[q] not in fixed]
        suffix[p] = 0
        possible[p] = 1 + max((possible[q] for q in ch), default=0)
        f = {}
        for q in ch:
            if -eid[q] not in fixed:
                f[q] = max(f.get(q, 0), 0)
            else:
                suffix[p] = max(suffix[p], 1+suffix[q])
                for r, d in front[q].items():
                    f[r] = max(f.get(r, 0), d+1)
        front[p] = f
    prefix = dict.fromkeys(nodes, 0)
    for p in reversed(nodes):
        if -eid[p] in fixed:
            if prefix[p]+1 >= 8:
                add()
            for q in child[p]:
                prefix[q] = max(prefix[q], prefix[p]+1)

    levels = {}
    @cache
    def height(p, k):
        nonlocal nv
        assert k > 0 and eid[p] not in fixed and -eid[p] not in fixed
        if k > possible[p]:
            return -TOP
        if k <= 1+suffix[p]:
            return -eid[p]
        nv += 1
        z = nv
        levels.setdefault(p, []).append((k,z))
        for q,d in front[p].items():
            tail = height(q, k-1-d)
            add(eid[p], -tail, z)
        return z

    for p in nodes:
        if eid[p] not in fixed and -eid[p] not in fixed:
            add(-height(p, 8-prefix[p]))
    for p, ls in levels.items():
        prev = -eid[p]
        for _, z in sorted(ls):
            add(-z, prev)
            prev = z
    return [[x] for x in units] + sorted(cs,key=lambda c:(len(c),c)), units, nv

def additions(f):
    f.seek(0)
    head = f.read(256)
    f.seek(0)
    if not head:
        return
    if head[:1] != b"a" and b"\0" not in head:
        for line in f:
            w = line.split()
            if w and w[0] != b"d":
                assert w[-1] == b"0"
                yield list(map(int, w[:-1]))
        return
    with mmap(f.fileno(), 0, access=ACCESS_READ) as data:
        i = 0
        while i < len(data):
            tag = data[i]
            i += 1
            assert tag in (97,100), (tag,i)
            if tag == 100:
                j = data.find(b"\0",i)
                assert j >= i
                i = j+1
                continue
            c = []
            while data[i]:
                z = sh = 0
                while True:
                    b = data[i]
                    i += 1
                    z |= (b & 127) << sh
                    if b < 128:
                        break
                    sh += 7
                c.append(-(z >> 1) if z & 1 else z >> 1)
            i += 1
            yield c

def check(cs, f):
    from itertools import chain
    h = sha256()
    steps = 0
    with Minisat22() as v:
        ok = True
        for c in cs:
            if ok:
                ok = v.add_clause(c,no_return=False)
        for c in chain(additions(f), ([],)):
            if steps % 8192 == 0 and monotonic()-start > 284:
                return False, steps, "checker timeout"
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False, steps, "non-RUP; not certified"
            steps += 1
            h.update((" ".join(map(str, (*c,0)))+"\n").encode())
            if not c:
                return True, steps, h.hexdigest()
            if ok:
                ok = v.add_clause(c,no_return=False)

def census(model, units):
    pos = {x for x in model if x > 0}
    assert all((abs(x) in pos) == (x>0) for x in units)
    B = [[False]*28 for _ in V]
    for (a,b), x in E.items():
        B[a][b] = B[b][a] = x in pos
    print("larger blue neighbors:", [[b for b in range(a+1,28) if B[a][b]]
                                      for a in V], flush=True)
    F = G = C = s9 = s4 = 0
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        s9 += 1
        if not B[a][i]:
            F += not (B[i][b] or B[b][h] or B[h][c] or B[c][g] or
                      B[g][d] or B[d][f] or B[f][e])
            G += not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                      B[c][f] or B[f][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4 += 1
        C += B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census", s9,s4,F,G,C, flush=True)
    assert (s9,s4,F,G,C) == (6906900,20475,0,0,0)

checked = []
for second in (21,20,19,18,17):
    cs, units, nv = instance(second)
    stop = min(start+222, monotonic()+58)
    if stop-monotonic() < 3:
        break
    print("branch 16, second blue =",second if second<21 else "none",
          "variables",nv,"clauses",len(cs),flush=True)
    proof = None
    with Cadical195(bootstrap_with=cs, with_proof=True) as s:
        s.configure({"factor":0,"condition":0,"block":0,"cover":0})
        ans = None
        while ans is None and monotonic() < stop:
            s.conf_budget(18000)
            ans = s.solve_limited()
        print("solver",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(s.get_model(),units)
            break
        if ans is False:
            proof = os.fdopen(os.dup(s.prfile.fileno()),"rb")
    if proof is not None:
        with proof:
            ok, steps, detail = check(cs,proof)
        print("certificate",second,ok,steps,detail,flush=True)
        if ok:
            checked.append(second)
    else:
        print("unresolved",second,flush=True)
print("certified second-blue cases (21 = none):",checked,
      "whole branch 16 certified:",len(checked)==5,flush=True)
```
