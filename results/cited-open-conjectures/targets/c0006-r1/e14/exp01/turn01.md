```python
from itertools import combinations
from functools import cache
from collections import Counter
from hashlib import sha256
from random import Random
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
word = tuple(map(int, "727272421242157110110360303063"))
n = len(word)
E = list(combinations(range(n), 2))
idx = {e: i for i, e in enumerate(E, 1)}
def edge(i, j):
    return idx[min(i, j), max(i, j)]
R0 = {idx[i,j] for i,j in E if (word[i]-word[j]) % 8 in (1,4,7)}
B0 = set(idx.values()) - R0
tri = [(idx[i,j], idx[i,k], idx[j,k]) for i,j,k in combinations(range(n),3)]
zig = (0,12,1,11,2,10,3,9,4,8,5,7,6)
def path_clause(s):
    return [edge(s[a], s[b]) for a,b in zip(zig, zig[1:])]

# Independent count, growing from the centre toward the two extremes.
def outward(R):
    d = {(i,j):1 for i,j in E if idx[i,j] not in R}
    for size in range(3,14):
        z = Counter()
        for (i,j), v in d.items():
            if size % 2:
                for x in range(i):
                    if idx[x,j] not in R:
                        z[x,j] += v
            else:
                for y in range(j+1,n):
                    if idx[i,y] not in R:
                        z[i,y] += v
        d = z
    return sum(d.values())

# Count outside-in completions, then unrank complete paths to obtain cuts.
rng = Random(413)
def paths(R, limit):
    blue = [[False]*n for _ in range(n)]
    for i,j in E:
        blue[i][j] = idx[i,j] not in R
    @cache
    def count(i,j,r):
        if not blue[i][j]:
            return 0
        if not r:
            return 1
        if r % 2:
            return sum(count(x,j,r-1) for x in range(i+1,j-r+1))
        return sum(count(i,x,r-1) for x in range(i+r,j))
    starts = [(i,j,count(i,j,11)) for i,j in E if j-i >= 12]
    total = sum(v for i,j,v in starts)
    ranks = range(total) if total <= limit else rng.sample(range(total),limit)
    cuts = []
    for rank in ranks:
        for i,j,v in starts:
            if rank < v:
                break
            rank -= v
        seq = [i,j]
        for r in range(11,0,-1):
            choices = (range(i+1,j-r+1) if r%2 else range(i+r,j))
            for x in choices:
                u,v = (x,j) if r%2 else (i,x)
                c = count(u,v,r-1)
                if rank < c:
                    break
                rank -= c
            else:
                raise AssertionError("invalid unranking")
            seq.append(x)
            i,j = u,v
        s = tuple(sorted(seq))
        assert tuple(s[a] for a in zig) == tuple(seq)
        assert not R.intersection(path_clause(s))
        cuts.append(s)
    count.cache_clear()
    return total, cuts

nt0 = sum(all(e in R0 for e in T) for T in tri)
np0, original = paths(R0,1000)
assert (len(R0), len(B0), nt0, np0, outward(R0)) == (174,261,0,53,53)
print("baseline red blue triangles AP13:",len(R0),len(B0),nt0,np0,flush=True)

cnf = [[-a,-b,-c] for a,b,c in tri]
top = len(E)
# Exact unary thresholds, truncated only above the largest needed threshold.
def thresholds(lits, cap):
    global top
    if len(lits)==1:
        return lits
    k = len(lits)//2
    L = thresholds(lits[:k],cap)
    H = thresholds(lits[k:],cap)
    m = min(cap,len(L)+len(H))
    U = list(range(top+1,top+m+1))
    top += m
    for p in range(len(L)+1):
        for q in range(min(len(H),m-p)+1):
            h = p+q
            if h:
                cnf.append(([-L[p-1]] if p else []) +
                           ([-H[q-1]] if q else []) + [U[h-1]])
            if h<m:
                cnf.append(([L[p]] if p<len(L) else []) +
                           ([H[q]] if q<len(H) else []) + [-U[h]])
    return U

A = thresholds(sorted(B0),9)
D = thresholds([-e for e in sorted(R0)],12)
cnf.extend([[-A[8]],[-D[11]]])
for a in range(8):
    cnf.append([-D[a+3], A[a]])   # D >= a+4 implies A >= a+1

# Every common red neighbour yields a disjoint pair of edges, one to delete.
pairs = {}
support = {}
for (i,j), e in idx.items():
    if e in B0:
        pp = []
        for v in range(n):
            if v not in (i,j) and edge(i,v) in R0 and edge(j,v) in R0:
                pp.append((1 << edge(i,v)) | (1 << edge(j,v)))
        pairs[e] = pp
        support[e] = sum(pp)
        if pp:
            cnf.append([-e] + ([D[len(pp)-1]] if len(pp)<=11 else []))
for e,f in combinations(sorted(B0),2):
    lb = max(len(pairs[e])+sum(not (p & support[e]) for p in pairs[f]),
             len(pairs[f])+sum(not (p & support[f]) for p in pairs[e]))
    if lb>=8:
        cnf.append([-e,-f]+([D[lb-1]] if lb<=11 else []))

seen = set(original)
# Seed useful single-deletion cuts. Each is just a labelled AP clause.
for e in sorted(R0):
    _, ss = paths(R0-{e},64)
    seen.update(ss)
for s in sorted(seen):
    cnf.append(path_clause(s))
print("seed path clauses",len(seen),"CNF",top,len(cnf),flush=True)

found = False
with Solver(name="g4",bootstrap_with=cnf) as sol:
    for t in (4,6,8):
        models = newcuts = 0
        while sol.solve(assumptions=[-A[t]]):
            R = {x for x in sol.get_model() if 1<=x<=len(E)}
            assert len(R-R0)<=t and len(R0-R)<=len(R-R0)+3
            assert not any(all(e in R for e in T) for T in tri)
            num, ss = paths(R,128)
            models += 1
            if not num:
                assert outward(R)==0
                def endpoints(es):
                    return [(i+1,j+1) for i,j in E if idx[i,j] in es]
                print("VERIFIED REPAIR",t,"A",endpoints(R-R0),"D",endpoints(R0-R),
                      "red triangles 0, blue AP13 0",flush=True)
                found = True
                break
            for s in ss:
                assert s not in seen
                seen.add(s)
                c = path_clause(s)
                cnf.append(c)
                sol.add_clause(c)
            newcuts += len(ss)
            if models%100==0:
                print("progress",t,models,newcuts,round(monotonic()-start,1),flush=True)
        if found:
            break
        print("UNSAT radius",t,"candidate models",models,"new path cuts",newcuts,
              "seconds",round(monotonic()-start,1),flush=True)

if not found:
    # Fresh assumption-free proof of the largest exclusion, replayed by RUP
    # in a different engine. Ignoring deletion lines is sound for RUP.
    with Solver(name="g4", bootstrap_with=cnf, with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    h = sha256()
    checked = 0
    with Solver(name="m22",bootstrap_with=cnf) as checker:
        done = not checker.propagate()[0]
        for line in proof:
            if done:
                break
            if line.startswith("d"):
                continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            c = row[:-1]
            assert not checker.propagate(assumptions=[-x for x in c])[0], ("non-RUP",checked,c)
            h.update((" ".join(map(str,row))+"\n").encode())
            checked += 1
            done = not checker.add_clause(c,no_return=False)
        assert done or not checker.propagate()[0]
    print("RUP CHECKED radius 8; vars clauses distinct_AP_cuts checked_additions SHA256",
          top,len(cnf),len(seen),checked,h.hexdigest(),flush=True)
```
