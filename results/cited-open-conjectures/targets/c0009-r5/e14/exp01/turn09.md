```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from math import comb
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(28)
P = list(combinations(V,2))
E = {p:j for j,p in enumerate(P,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
order = (0,8,1,7,2,6,3,5,4)
def e(a,b):
    return E[min(a,b),max(a,b)]
def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Count actual occurrences of each end edge in the two ordered targets.
ranks = [tuple(sorted((u,v))) for t in (order,tuple(8-j for j in order))
         for u,v in zip(t,t[1:])]
multiplicity = [sum(choose(x,u)*choose(y-x-1,v-u-1)*choose(27-y,8-v)
                    for u,v in ranks) for x,y in L]
print("end-edge target multiplicities, zero-based lex order:",multiplicity,flush=True)
eligible = [i for i,v in enumerate(multiplicity) if v]
print("possible first indices after removing path-irrelevant blue edges:",
      eligible,flush=True)

# Minimize just the NUMBER OF BLUE END EDGES, never modifying the middle.
# Inside branch 16 all surviving free blue end edges must be critical:
# deleting one must create a red target. The distinguished left edge can
# also be required critical: if deletable, delete it. With right[16] red
# this contradicts the checked higher branches and two-red-ends result.
# With right[16] blue, reflect to stay in branch 16 with fewer blue ends.
i = 16
root = [E[L[i]], *(-E[p] for j in range(i) for p in (L[j],R[j]))]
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
def conj(lits):
    lits = tuple(dict.fromkeys(lits))
    if -T in lits or any(-x in fixed for x in lits):
        return -T
    lits = tuple(x for x in lits if x != T and x not in fixed)
    if not lits: return T
    if len(lits)==1: return lits[0]
    z = fresh()
    for x in lits: add(-z,x)
    add(z,*(-x for x in lits))
    return z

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
for a,b,c,d in combinations(V,4):
    c4 = (-E[a,b],-E[b,c],-E[c,d],-E[a,d])
    if any(-x in fixed for x in c4):
        add(*c4)

# Project all paths meeting an end in at least five vertices. The
# outsiders are separated along the path and each needs red edges to
# its one or two specified end neighbors. Match their requirements
# as a strictly increasing subsequence, with no restriction on colors.
def vertex(side,x):
    return 27-x if side else x
@cache
def match(side,req,h):
    if not req: return T
    if h-6<len(req): return -T
    skip = match(side,req,h-1)
    prefix = match(side,req[:-1],h-1)
    take = conj((prefix,*(-e(vertex(side,h),vertex(side,x)) for x in req[-1])))
    if skip==-T: return take
    if take==-T: return skip
    z = fresh()
    add(-skip,z)
    add(-take,z)
    add(-z,skip,take)
    return z

wits = {e(*p):[] for p in L+R if -e(*p) not in fixed}
modes = []
for side in (0,1):
    for m in (5,6,7):
        for S in combinations(range(7),m):
            labels = S+tuple(range(7,7+9-m))
            for d,t in enumerate((order,tuple(8-j for j in order))):
                p = [labels[j] for j in t]
                req = [[] for _ in range(9-m)]
                inner = []
                for a,b in zip(p,p[1:]):
                    a,b = sorted((a,b))
                    assert a<7
                    if b<7:
                        inner.append(e(vertex(side,a),vertex(side,b)))
                    else:
                        req[b-7].append(a)
                req = tuple(tuple(sorted(xs)) for xs in req)
                z = match(side,req,27)
                add(-z,*inner)
                for x in inner:
                    if x not in wits: continue
                    w = conj((z,*(-y for y in inner if y!=x)))
                    if w==-T: continue
                    wits[x].append(w)
                    if x==E[L[i]]:
                        modes.append((S,d,w))
for x,ws in wits.items():
    add(-x,*dict.fromkeys(ws))

# Every nine-path using an end edge meets that end in at least five
# vertices. Cross-check the witness template coverage by counting all
# choices of its outside labels, before simplification by branch units.
for j,(x,y) in enumerate(L):
    count = 0
    for m in (5,6,7):
        for S in combinations(range(7),m):
            if x not in S or y not in S: continue
            count += ranks.count((S.index(x),S.index(y)))*comb(21,9-m)
    assert count==multiplicity[j]
base = [[x] for x in root]+sorted(cs,key=lambda c:(len(c),c))
print("branch 16 normalized-end CNF",nv,len(base),"pivot witness modes",
      [(s,d) for s,d,_ in modes],flush=True)

def check(cnf,f):
    f.seek(0)
    h = sha256()
    steps = 0
    with Minisat22() as v:
        ok = True
        for c in cnf:
            if ok: ok = v.add_clause(c,no_return=False)
        for line in chain(f,(b"0",)):
            w = line.split()
            if not w or w[0]==b"d": continue
            assert w[-1]==b"0"
            c = list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False,steps,"non-RUP"
            steps += 1
            h.update(b" ".join(w)+b"\n")
            if not c: return True,steps,h.hexdigest()
            if steps%8192==0 and monotonic()>start+284:
                return False,steps,"checker timeout"
            if ok: ok=v.add_clause(c,no_return=False)

def census(model):
    pos = {x for x in model if x>0}
    assert all((abs(x) in pos)==(x>0) for x in root)
    B = [[False]*28 for _ in V]
    for (a,b),x in E.items(): B[a][b]=B[b][a]=x in pos
    print("larger blue neighbors:",[[b for b in range(a+1,28) if B[a][b]]
                                    for a in V],flush=True)
    F=G=C=s9=s4=0
    for a,b,c,d,e0,f,g,h,i0 in combinations(V,9):
        s9 += 1
        if not B[a][i0]:
            F += not (B[i0][b] or B[b][h] or B[h][c] or B[c][g] or
                      B[g][d] or B[d][f] or B[f][e0])
            G += not (B[a][h] or B[h][b] or B[b][g] or B[g][c] or
                      B[c][f] or B[f][d] or B[d][e0])
    for a,b,c,d in combinations(V,4):
        s4 += 1
        C += B[a][b] and B[b][c] and B[c][d] and B[a][d]
    print("independent census",s9,s4,F,G,C,flush=True)
    assert (s9,s4,F,G,C)==(6906900,20475,0,0,0)

checked = []
modes.sort(key=lambda t:(-len(t[0]),t[0],t[1]))
for j,(S,d,w) in enumerate(modes):
    sec = min(65,(start+244-monotonic())/(len(modes)-j))
    if sec<2: break
    cnf = base+[[w]]
    with Glucose4(bootstrap_with=cnf,with_proof=True) as g:
        timer=Timer(sec,g.interrupt)
        timer.start()
        try:
            ans=g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            g.clear_interrupt()
        print("left-critical mode",S,d,"solver",ans,"conflicts",
              g.accum_stats()["conflicts"],flush=True)
        if ans is True:
            census(g.get_model())
            break
        if ans is False:
            ok,steps,h=check(cnf,g.prfile)
            print("RUP",ok,steps,h,flush=True)
            if ok: checked.append((S,d))
print("certified modes",checked,"out of",len(modes),
      "whole branch 16 certified:",len(checked)==len(modes),flush=True)
```
