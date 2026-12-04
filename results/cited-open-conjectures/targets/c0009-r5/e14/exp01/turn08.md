```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
P = list(combinations(V, 2))
E = {p:i for i,p in enumerate(P,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
root = [E[L[16]], *(-E[p] for j in range(16) for p in (L[j],R[j]))]
bits = [E[p] for p in L[17:]+R[16:]]
assert len(bits)==9
rank = (0,8,1,7,2,6,3,5,4)
def direct(s):
    t = [s[j] for j in rank]
    return tuple(E[min(a,b),max(a,b)] for a,b in zip(t,t[1:]))

base = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv
arc = {p:fresh() for p in P if 1<p[1]-p[0]<27}
for a,b,c in combinations(V,3):
    for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                    ((b,c),(a,b),(a,c),-1)):
        if p in arc:
            base.append((-E[x],-E[y],d*arc[p]))
@cache
def path(k,l,r,d):
    assert r-l+1>=k>=2
    z = fresh()
    skip = []
    if r-l+1>k:
        s = path(k,l+1,r,1) if d else path(k,l,r-1,0)
        base.append((-s,z))
        skip = [s]
    e = E[l,r]
    if k==2:
        base.append((e,z))
    else:
        t = path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        base.append((e,-t,z))
        base.append(tuple([-z,*skip,t]))
        base.append((-z,path(k-1,l,r,d)))
    base.append(tuple([-z,*skip,-e]))
    return z
for a,b in P:
    if b-a>=8:
        base.extend(((E[a,b],-path(8,a+1,b,1)),(E[a,b],-path(8,a,b-1,0))))
cycles = [(-E[a,b],-E[b,c],-E[c,d],-E[a,d]) for a,b,c,d in combinations(V,4)]
extra = []
for m in (6,7):
    for inner in combinations(range(7),m):
        for outer in combinations(range(7,28),9-m):
            s = inner+outer
            t = tuple(27-j for j in reversed(s))
            extra.extend(direct(h) for h in (s,s[::-1],t,t[::-1]))
for a in range(20):
    for rest in combinations(range(a+1,min(28,a+11)),8):
        s = (a,*rest)
        base.extend((direct(s),direct(s[::-1])))

def formula(units):
    fixed = set(units)
    cs = set()
    for seq,limit in ((base,8),(cycles,3),(extra,6)):
        for c in seq:
            if not any(x in fixed for x in c):
                s = tuple(sorted(x for x in c if -x not in fixed))
                if len(s)<=limit:
                    cs.add(s)
    return [[x] for x in units]+sorted(cs,key=lambda c:(len(c),c))

def solve(s,seconds,assumptions=()):
    timer = Timer(seconds,s.interrupt)
    timer.start()
    try:
        return s.solve_limited(assumptions=list(assumptions),expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def check(cs,f):
    f.seek(0)
    h = sha256()
    steps = 0
    with Minisat22() as v:
        ok = True
        for c in cs:
            if ok:
                ok = v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w = line.split()
            if not w or w[0]==b"d":
                continue
            assert w[-1]==b"0"
            c = list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False,steps,"non-RUP"
            steps += 1
            h.update(b" ".join(w)+b"\n")
            if not c:
                return True,steps,h.hexdigest()
            if steps%8192==0 and monotonic()>start+284:
                return False,steps,"checker timeout"
            if ok:
                ok = v.add_clause(c,no_return=False)

def census(model,units):
    pos = set(x for x in model if x>0)
    B = [[False]*28 for _ in V]
    for (a,b),x in E.items():
        B[a][b] = B[b][a] = x in pos
    assert all((abs(x) in pos)==(x>0) for x in units)
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    f = g = c4 = s9 = s4 = 0
    for a,b,c,d,e,f1,g1,h,i in combinations(V,9):
        s9 += 1
        if not B[a][i]:
            f += not (B[i][b] or B[b][h] or B[h][c] or B[c][g1] or
                      B[g1][d] or B[d][f1] or B[f1][e])
            g += not (B[a][h] or B[h][b] or B[b][g1] or B[g1][c] or
                      B[c][f1] or B[f1][d] or B[d][e])
    for a,b,c,d in combinations(V,4):
        s4 += 1
        c4 += B[a][b] and B[b][c] and B[c][d] and B[d][a]
    print("independent census",s9,s4,(f,g,c4),flush=True)
    assert (s9,s4,f,g,c4)==(6906900,20475,0,0,0)

def assignment(mask):
    return [v if mask>>j&1 else -v for j,v in enumerate(bits)]
assign = [set(assignment(m)) for m in range(512)]
remaining = set(range(512))

# Discharge any mask already containing a monotone end cycle, using its
# actual four edges. This does not impose any condition on the middle.
for m,ass in enumerate(assign):
    blue = ass | set(root)
    if any(all(-x in blue for x in c) for c in cycles
           if all(-x in set(bits) | {E[L[16]]} for x in c)):
        remaining.remove(m)
local_count = 512-len(remaining)
print("branch 16: bit order L17..20,R16..20; masks with explicit end C4:",
      local_count,flush=True)

# Search concrete end assignments incrementally, then generalize each
# UNSAT core by dropping end literals. Only a fresh checked refutation
# of the generalized cube is allowed to remove its covered assignments.
common = formula(root)
checked = []
tried = set()
found = False
with Glucose4(bootstrap_with=common) as search:
    while remaining-tried and monotonic()<start+242:
        options = remaining-tried
        m = max(options,key=lambda x:(min(((x^y).bit_count() for y in tried),
                                         default=0),x.bit_count(),-x))
        tried.add(m)
        cube = assignment(m)
        ans = solve(search,2.4,cube)
        if ans is True:
            census(search.get_model(),root+cube)
            found = True
            break
        if ans is None:
            continue
        core = list(search.get_core() or [])
        assert set(core)<=set(cube)
        for x in list(core):
            if monotonic()>start+245:
                break
            if x not in core:
                continue
            smaller = [y for y in core if y!=x]
            res = solve(search,0.6,smaller)
            if res is True:
                census(search.get_model(),root+smaller)
                found = True
                break
            if res is False:
                core = list(search.get_core() or [])
                assert set(core)<=set(smaller)
        if found:
            break
        cs = formula(root+core)
        with Glucose4(bootstrap_with=cs,with_proof=True) as cert:
            res = solve(cert, min(10,max(0.1,start+253-monotonic())))
            if res is True:
                census(cert.get_model(),root+core)
                found = True
                break
            if res is None:
                print("cube reproof timed out; no exclusion",m,flush=True)
                continue
            ok,steps,h = check(cs,cert.prfile)
        if ok:
            signed = sorted(((bits.index(abs(x))+1)*(1 if x>0 else -1)
                             for x in core),key=abs)
            covered = {x for x in remaining if set(core)<=assign[x]}
            remaining -= covered
            checked.append((signed,len(covered),steps,h))
            print("certified cube: signed one-based bits",signed,"new masks",
                  len(covered),"RUP",steps,h,"remaining",len(remaining),flush=True)
            search.add_clause([-x for x in core])
        else:
            print("uncertified",m,steps,h,flush=True)
print("branch 16: masks=512; direct-cycle exclusions",local_count,
      "new proof-covered nonlocal masks",512-local_count-len(remaining),
      "unresolved",len(remaining),"representatives tried",len(tried),
      "checked nonlocal cubes",len(checked),"verified SAT",found,flush=True)
```
