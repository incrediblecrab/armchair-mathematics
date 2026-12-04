```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
rank = (0,8,1,7,2,6,3,5,4)
orders = (rank, tuple(8-j for j in rank))
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]

def ep(a,b):
    return (a,b) if a<b else (b,a)

def proofcheck(cs,f,deadline):
    f.seek(0)
    h = sha256()
    cnt = 0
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
                return False,cnt,"non-RUP"
            cnt += 1
            h.update(b" ".join(w)+b"\n")
            if not c:
                return True,cnt,h.hexdigest()
            if cnt%8192==0 and monotonic()>deadline:
                return False,cnt,"checker timeout"
            if ok:
                ok = v.add_clause(c,no_return=False)

# Compress an actual private witness for a blue end edge to its seven
# end vertices and its 2, 3, or 4 exterior vertices, retaining their order.
# First classify exactly which local witness templates extend even on
# this small induced graph. Different private witnesses need not coincide.
local = {}
for n in (9,10,11):
    D = {p:j for j,p in enumerate(combinations(range(n),2),1)}
    cs = [tuple(D[ep(s[a],s[b])] for a,b in zip(q,q[1:]))
          for s in combinations(range(n),9) for q in orders]
    cs += [(-D[a,b],-D[b,c],-D[c,d],-D[a,d])
           for a,b,c,d in combinations(range(n),4)]
    local[n] = D,cs,Glucose4(bootstrap_with=cs)

templates = []
for m in (5,6,7):
    n = 7+9-m
    D = local[n][0]
    for S in combinations(range(7),m):
        s = S+tuple(range(7,n))
        for d,q in enumerate(orders):
            req = [[] for _ in range(n-7)]
            inner = []
            cross = []
            for u,v in zip(q,q[1:]):
                a,b = ep(s[u],s[v])
                assert a<7
                if b<7:
                    inner.append(L.index((a,b)))
                else:
                    req[b-7].append(a)
                    cross.append(-D[a,b])
            templates.append((n,tuple(inner),tuple(tuple(sorted(t)) for t in req),
                              tuple(cross),S,d))
eligible = sorted({x for _,inner,*_ in templates for x in inner})
assert eligible==[10,13,14,15,16,17,18,19,20]
endcycles = [set(L.index(p) for p in ((a,b),(b,c),(c,d),(a,d)))
             for a,b,c,d in combinations(range(7),4)]

profiles = {}
badcycle = noprivate = localno = localyes = localsteps = 0
localhash = sha256()
for mask in range(1<<len(eligible)):
    blue = {x for j,x in enumerate(eligible) if mask>>j&1}
    if any(c<=blue for c in endcycles):
        badcycle += 1
        continue
    possible = {x:[] for x in blue}
    for t,(n,inner,req,cross,S,d) in enumerate(templates):
        hit = blue.intersection(inner)
        if len(hit)!=1:
            continue
        x = next(iter(hit))
        D,cs,g = local[n]
        units = [D[p] if j in blue else -D[p] for j,p in enumerate(L)]+list(cross)
        if g.solve(assumptions=units):
            localyes += 1
            possible[x].append(t)
        else:
            localno += 1
            cnf = [[z] for z in units]+cs
            with Glucose4(bootstrap_with=cnf,with_proof=True) as cert:
                assert not cert.solve()
                ok,cnt,h = proofcheck(cnf,cert.prfile,start+275)
                assert ok,(mask,t,cnt,h)
                localsteps += cnt
                localhash.update(f"{mask} {t} {cnt} {h}\n".encode())
    if all(possible.values()):
        profiles[mask] = possible
    else:
        noprivate += 1
for D,cs,g in local.values():
    g.delete()

def first(mask):
    return next((x for j,x in enumerate(eligible) if mask>>j&1),21)

hist = {j:sum(first(m)==j for m in profiles) for j in eligible+[21]}
print("normalized end profiles out of 512:",len(profiles),
      "end-cycle exclusions",badcycle,"no-private-witness exclusions",noprivate,
      "by first index:",hist,flush=True)
print("local witness tests: SAT",localyes,"checked UNSAT",localno,
      "total RUP additions",localsteps,"aggregate SHA-256",localhash.hexdigest(),flush=True)

# Work on branch 16. Minimize blue edges at the two ends only. If this
# removes the pivot on both ends, it gives a previously refuted branch
# 17..20 (or two red ends); if the right pivot survives, reflect.
# Thus every avoiding branch-16 coloring has an end-minimal representative
# here, with every remaining blue end edge having a private red-path witness.
V = range(28)
P = list(combinations(V,2))
E = {p:j for j,p in enumerate(P,1)}
root = [E[L[16]], *(-E[p] for j in range(16) for p in (L[j],R[j]))]
fixed = set(root)
T = 10**8
nv = len(E)
cs = set()
def fresh():
    global nv
    nv += 1
    return nv
def add(*c):
    if T not in c and not any(x in fixed for x in c):
        cs.add(tuple(sorted({x for x in c if x != -T and -x not in fixed})))
arc = {p:fresh() for p in P if 1<p[1]-p[0]<27}
for a,b,c in combinations(V,3):
    for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                    ((b,c),(a,b),(a,c),-1)):
        if p in arc:
            add(-E[x],-E[y],d*arc[p])
@cache
def path(k,l,r,d):
    if r-l+1<k: return -T
    if k==1: return T
    z = fresh()
    s = path(k,l+1,r,1) if d else path(k,l,r-1,0)
    t = path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
    add(-s,z)
    add(E[l,r],-t,z)
    add(-z,s,-E[l,r])
    add(-z,s,t)
    if k>2: add(-z,path(k-1,l,r,d))
    return z
for a,b in P:
    if b-a>=8:
        add(E[a,b],-path(8,a+1,b,1))
        add(E[a,b],-path(8,a,b-1,0))

def vertex(side,x):
    return 27-x if side else x
@cache
def match(side,req,h):
    if not req: return T
    if h-6<len(req): return -T
    skip = match(side,req,h-1)
    pre = match(side,req[:-1],h-1)
    take = [pre]+[-E[ep(vertex(side,h),vertex(side,x))] for x in req[-1]]
    z = fresh()
    add(-skip,z)
    add(*(-x for x in take),z)
    for x in take:
        add(-z,skip,x)
    return z
for side in (0,1):
    end = R if side else L
    for m in range(512):
        if first(m)<16 or (not side and first(m)!=16):
            continue
        guard = [-E[end[x]] if m>>j&1 else E[end[x]] for j,x in enumerate(eligible)]
        if m not in profiles:
            add(*guard)
            continue
        for x,ts in profiles[m].items():
            add(*guard,*(match(side,templates[t][2],27) for t in ts))
    for n,inner,req,_,S,d in templates:
        add(-match(side,req,27),*(E[end[x]] for x in inner))

# These are the independently checked branch-16 subcube exclusions
# from turn 8. Also use each reflection when right[16] is blue.
cubes = [(1,2,4),(1,2,3,6),(1,3,4,7),(2,4),(1,3,4),(1,2,3),
         (1,5,6,7,8),(1,4,5,6),(1,2,5,9),(1,3,6,7),(1,3,5,9),
         (1,2,6,8,9),(1,4,7),(2,3,6,7,8),(3,4,6),(1,2,-5,6,7),
         (1,2,5,-6,-7,8),(3,4,5)]
bits = L[17:]+R[16:]
def refl(p):
    return 27-p[1],27-p[0]
for cube in cubes:
    for side in (0,1):
        clause = [-E[R[16]]] if side else []
        for v in cube:
            p = bits[abs(v)-1]
            z = E[refl(p) if side else p]
            clause.append(-z if v>0 else z)
        add(*clause)

def maskunits(end,m):
    return [E[end[x]] if m>>j&1 else -E[end[x]] for j,x in enumerate(eligible)]
def permitted(a,b):
    truth = set(maskunits(L,a)+maskunits(R,b))
    for side in (0,1):
        if side and E[R[16]] not in truth: continue
        for cube in cubes:
            lits = [(1 if v>0 else -1)*E[refl(bits[abs(v)-1]) if side else bits[abs(v)-1]]
                    for v in cube]
            if all(x in truth for x in lits): return False
    return True
options = {a:[b for b in sorted(profiles) if first(b)>=16 and permitted(a,b)]
           for a in profiles if first(a)==16}
base = [[u] for u in root]+sorted(cs,key=lambda c:(len(c),c))
print("branch 16: viable right profile count by left mask (bit order",eligible,"):",
      {a:len(bs) for a,bs in options.items()},
      "CNF vars/clauses",nv,len(base),flush=True)

def census(model,units):
    pos = set(x for x in model if x>0)
    assert all((abs(x) in pos)==(x>0) for x in units)
    B = [[False]*28 for _ in V]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F=G=C=s9=s4=0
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
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked = []
todo = sorted((a for a,bs in options.items() if bs),
              key=lambda a:(len(options[a]),-a.bit_count(),a))
for j,a in enumerate(todo):
    seconds = min(45,(start+224-monotonic())/min(6,len(todo)-j))
    if seconds<3: break
    units = maskunits(L,a)
    cnf = base+[[x] for x in units]
    with Glucose4(bootstrap_with=cnf,with_proof=True) as g:
        timer=Timer(seconds,g.interrupt)
        timer.start()
        try:
            ans=g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            g.clear_interrupt()
        if ans is True:
            census(g.get_model(),root+units)
            break
        if ans is False:
            ok,steps,h=proofcheck(cnf,g.prfile,start+280)
            print("normalized left mask",a,"RUP",ok,steps,h,flush=True)
            if ok: checked.append(a)
        else:
            print("normalized left mask",a,"unresolved",g.accum_stats()["conflicts"],flush=True)
print("new checked left profiles",checked,"normalized profile pairs remaining",
      sum(len(bs) for a,bs in options.items() if a not in checked),flush=True)
```
