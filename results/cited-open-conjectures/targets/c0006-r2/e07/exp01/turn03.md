```python
from itertools import combinations, combinations_with_replacement, groupby, islice, pairwise
from collections import defaultdict, Counter
from hashlib import sha256
from math import comb
from pysat.solvers import Minisat22, Glucose3

# Self-contained: regenerate the cuts and check the proof in this same run.
P = [int(x, 16) for x in (
    "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 "
    "7e0 290 1c8 a4 52 29 0 0 0 0 0 0").split()]
E = [None] + [(i,j) for j in range(24,28) for i in range(j)]
V = {e:i for i,e in enumerate(E) if i}
def old(i,j):
    i,j = sorted((i,j))
    return (P[i] >> (j-i-1)) & 1
def ge(a,h):
    assert 0 <= a < 4 and 1 <= h <= 24
    return 102 + 24*a + h
base = [(-ge(a,h+1),ge(a,h)) for a in range(4) for h in range(1,24)]
base += [(-ge(a,h),ge(a+1,h)) for a in range(3) for h in range(1,25)]
def assume(g):
    return [v for a,h in enumerate(g)
            for v in ([ge(a,h)] if h else []) + ([-ge(a,h+1)] if h<24 else [])]
def order(g):
    return sorted(range(24+len(g)),
                  key=lambda x: (x,1,0) if x<24 else (g[x-24],0,x))
def matrix(ids, positives):
    n = len(ids)
    A = [[0]*n for _ in ids]
    for i,j in combinations(range(n),2):
        x,y = sorted((ids[i],ids[j]))
        A[i][j] = A[j][i] = old(x,y) if y<24 else int(V[x,y] in positives)
    return A

def copies(A, red):
    n = len(A)
    if red:
        for a,b,c,d in combinations(range(n),4):
            if A[a][b] and A[b][c] and A[c][d] and A[a][d]:
                yield (a,b,c,d)
        return
    def grow(l,h,m,left,p):
        if not m:
            yield p
        elif left:
            for t in range(l+1,h-m+1):
                if not A[h][t]:
                    yield from grow(t,h,m-1,False,p+(t,))
        else:
            for t in range(l+m,h):
                if not A[l][t]:
                    yield from grow(l,t,m-1,True,p+(t,))
    for a in range(n-8):
        for i in range(a+8,n):
            if not A[a][i]:
                yield from grow(a,i,7,True,(a,i))

def cut(ids,p,red):
    clause = []
    path = tuple(ids[i] for i in p)
    for x,y in pairwise(path + (path[:1] if red else ())):
        x,y = sorted((x,y))
        if y >= 24:
            clause.append(-V[x,y] if red else V[x,y])
        else:
            assert old(x,y) == red
    assert clause
    for x,y in pairwise([ids[i] for i in sorted(p)]):
        if x < 24 <= y:
            clause.append(-ge(y-24,x+1))
        if y < 24 <= x:
            clause.append(ge(x-24,y+1))
    return tuple(sorted(clause))

def singles():
    by = defaultdict(set)
    for h in range(25):
        ids = order((h,))
        for red in (True,False):
            A = matrix(ids,range(1,103) if red else ())
            for p in copies(A,red):
                c = tuple(v for v in cut(ids,p,red) if abs(v)<=102)
                by[c].add(h)
    out = set()
    for c,hs in by.items():
        for _, grp in groupby(enumerate(sorted(hs)),lambda t:t[1]-t[0]):
            run = [h for _,h in grp]
            for a in range(4):
                z = [(1 if v>0 else -1)*V[E[abs(v)][0],24+a] for v in c]
                if run[0]:
                    z.append(-ge(a,run[0]))
                if run[-1]<24:
                    z.append(ge(a,run[-1]+1))
                out.add(tuple(sorted(z)))
    return out

seed = (1,8,9,14)
clones = list(range(24))+[h-1 for h in seed]
pref = {v for (i,j),v in V.items() if clones[i]!=clones[j] and old(clones[i],clones[j])}
gaps = [seed]+[g for g in combinations_with_replacement(range(25),4) if g!=seed]
assert len(gaps)==20475 and len(base)==164 and len(V)==102
one = singles()
with Minisat22(bootstrap_with=base+sorted(one)) as s:
    valid = [h for h in range(25) if s.solve(assumptions=assume((h,)*4))]
print("Individually feasible insertion gaps (number of old vertices before new):",valid,
      "placements surviving one-new copies:",comb(len(valid)+3,4),flush=True)

cuts, rounds = set(), 0
with Minisat22(bootstrap_with=base) as s:
    s.set_phases([v if v in pref else -v for v in range(1,103)])
    for idx,g in enumerate(gaps):
        if idx==1:
            for c in sorted(one-cuts):
                s.add_clause(c)
            cuts.update(one)
        ass = assume(g)
        ids = order(g)
        while s.solve(assumptions=ass):
            A = matrix(ids,{v for v in s.get_model() if 0<v<=102})
            new = {cut(ids,p,red) for red in (True,False)
                   for p in islice(copies(A,red),512)}
            rounds += 1
            if not new:
                rc = sum(A[a][b]*A[b][c]*A[c][d]*A[d][a]
                         for a,b,c,d in combinations(range(28),4))
                bc = sum(not(A[a][i] or A[b][i] or A[b][h] or A[c][h] or A[c][g0]
                             or A[d][g0] or A[d][f] or A[e][f])
                         for a,b,c,d,e,f,g0,h,i in combinations(range(28),9))
                masks = [sum(A[i][j] << (j-i-1) for j in range(i+1,28)) for i in range(28)]
                print("SAT gaps",g,"row masks"," ".join(f"{r:x}" for r in masks),
                      "counts",comb(28,4),rc,comb(28,9),bc,flush=True)
                assert rc==bc==0
                raise SystemExit
            assert not new.intersection(cuts)
            for c in sorted(new):
                s.add_clause(c)
            cuts.update(new)
        core = s.get_core() or []
        if idx==0:
            print("Seed placement UNSAT after",rounds,"models; core",core,flush=True)
        if not core:
            break
        s.add_clause([-v for v in core])
print("Placement exhaustion; separating models",rounds,"distinct copy clauses",len(cuts),flush=True)

# Discard every placement assumption and assumption-core blocking clause.
# Extract a smaller UNSAT subset of the copy clauses alone, keeping base fixed.
small = sorted(cuts)
for _ in range(3):
    with Minisat22(bootstrap_with=base) as s:
        for i,c in enumerate(small,199):
            s.add_clause([-i,*c])
        assert not s.solve(assumptions=list(range(199,199+len(small))))
        selected = sorted(s.get_core())
    reduced = [small[i-199] for i in selected]
    if len(reduced)==len(small):
        break
    small = reduced
print("Global UNSAT copy-clause subset:",len(small),flush=True)

# Independent semantics check. Falsify a retained clause; use only the
# forced-colour edges and forced order comparisons to find an actual copy.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
oldmask = [[0]*28 for _ in range(2)]
for i,j in combinations(range(24),2):
    col = old(i,j)
    oldmask[col][i] |= 1<<j
    oldmask[col][j] |= 1<<i

def forced(A,lo,hi,red):
    succ,pred = [0]*28,[0]*28
    for x in range(28):
        for y in range(28):
            before = (x<y if (x<24)==(y<24) else
                      x<lo[y-24] if x<24 else hi[x-24]<=y)
            if before:
                succ[x] |= 1<<y
                pred[y] |= 1<<x
    out = [v&w for v,w in zip(A,succ)]
    if red:
        return any(out[a]&out[c] for a in range(28) for b in bits(out[a]) for c in bits(out[b]))
    # Reconstruct AP9 from its central edge outwards, not by the separator.
    st = {(l,h) for l in range(28) for h in bits(out[l])}
    for k in range(7):
        if k%2==0:
            st = {(x,h) for l,h in st for x in bits(pred[l]&A[h])}
        else:
            st = {(l,y) for l,h in st for y in bits(succ[h]&A[l])}
        if not st:
            return False
    return True

hist = Counter()
for c in small:
    terms = [v for v in c if abs(v)<=102]
    red = terms[0]<0
    assert all((v<0)==red for v in terms)
    A = oldmask[red].copy()
    used = set()
    for v in terms:
        x,y = E[abs(v)]
        A[x] |= 1<<y
        A[y] |= 1<<x
        used.update(z-24 for z in (x,y) if z>=24)
    lo,hi = [0]*4,[24]*4
    for v in c:
        if abs(v)>102:
            a,r = divmod(abs(v)-103,24)
            if v<0:
                lo[a] = max(lo[a],r+1)
            else:
                hi[a] = min(hi[a],r)
    for a in (1,2,3):
        lo[a] = max(lo[a],lo[a-1])
    for a in (2,1,0):
        hi[a] = min(hi[a],hi[a+1])
    assert all(l<=h for l,h in zip(lo,hi))
    if not forced(A,lo,hi,red):
        a, = used
        for g in range(lo[a],hi[a]+1):
            l,h = lo.copy(),hi.copy()
            l[a] = h[a] = g
            assert forced(A,l,h,red)
    hist[("red" if red else "blue",len(used))] += 1
print("Verified by colour and number of new vertices:",sorted(hist.items()),flush=True)

cnf = base+small
with Glucose3(bootstrap_with=cnf, with_proof=True) as s:
    assert not s.solve()
    proof = s.get_proof()
assert proof is not None

# Independent DRUP checker; watched positions may change between calls,
# but assignments are fresh. Retaining deleted proven clauses is sound.
watch, db, units = defaultdict(list), [], []
def add(c):
    d = list(dict.fromkeys(c))
    if any(-v in d for v in d):
        return
    if len(d)==1:
        units.append(d[0])
    elif d:
        for v in d[:2]:
            watch[v].append(len(db))
        db.append(d)
def rup(c):
    val = [0]*199
    queue = []
    for z in [*units,*(-v for v in c)]:
        if val[abs(z)]==-z:
            return True
        if not val[abs(z)]:
            val[abs(z)] = z
            queue.append(z)
    for z in queue:
        bucket = watch[-z]
        i = 0
        while i<len(bucket):
            ci = bucket[i]
            d = db[ci]
            if d[0]==-z:
                d[0],d[1] = d[1],d[0]
            assert d[1]==-z
            o = d[0]
            if val[abs(o)]!=o:
                for k in range(2,len(d)):
                    t = d[k]
                    if val[abs(t)]!=-t:
                        d[1],d[k] = t,-z
                        watch[t].append(ci)
                        bucket[i] = bucket[-1]
                        bucket.pop()
                        break
                else:
                    if val[abs(o)]==-o:
                        return True
                    val[abs(o)] = o
                    queue.append(o)
                    i += 1
                continue
            i += 1
    return False

for c in cnf:
    add(c)
checked = []
for raw in [*proof,"0"]:
    tok = raw.split()
    if not tok or tok[0]=="d":
        continue
    seq = list(map(int,tok))
    assert seq[-1]==0 and all(0<abs(v)<=198 for v in seq[:-1])
    c = seq[:-1]
    assert rup(c), ("non-RUP addition",len(checked)+1,c)
    checked.append(c)
    if not c:
        break
    add(c)
assert checked[-1]==[]
def lines(clauses):
    return "".join(" ".join(map(str,(*c,0)))+"\n" for c in clauses)
cnfdata = (f"p cnf 198 {len(cnf)}\n"+lines(cnf)).encode()
proofdata = lines(checked).encode()
print("CERTIFIED: all 20475 placements UNSAT;",len(base),"order clauses +",len(small),
      "independently validated copy clauses;",len(checked),"RUP additions through empty clause.")
print("CNF SHA-256",sha256(cnfdata).hexdigest())
print("DRUP SHA-256",sha256(proofdata).hexdigest())
```
