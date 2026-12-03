```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="mc4-ap9-edits-"))
print("WORK", work, flush=True)
src = r'''
import json, random, time
from itertools import combinations
from pathlib import Path
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

W = Path(__file__).parent
rows = [int(x, 16) for x in
        "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]
def parent(i, j):
    return (rows[i] >> (j-i-1)) & 1

pairs = list(combinations(range(28), 2))
E = np.zeros((28,28), dtype=np.int32)
for v,(i,j) in enumerate(pairs,1):
    E[i,j] = E[j,i] = v
def P(s,i):
    return 379 + 24*s + i  # old i precedes new s

fixed = (1,8,9,14)
def order(gaps):
    return sorted(range(28), key=lambda v: (v,4) if v<24 else (gaps[v-24],v-24))
def gap_assumptions(gaps):
    return [v for s,g in enumerate(gaps)
            for v in ([P(s,g-1)] if g else []) + ([-P(s,g)] if g<24 else [])]

mismatch = [int(E[i,j]) * (-1 if parent(i,j) else 1)
            for i,j in combinations(range(24),2)]
assert len(mismatch)==276 and sum(x<0 for x in mismatch)==158
tot = ITotalizer(lits=mismatch, ubound=8, top_id=P(3,23))
base = [[-P(s,i+1),P(s,i)] for s in range(4) for i in range(23)]
base += [[-P(s,i),P(s+1,i)] for s in range(3) for i in range(24)]
assert len(base)==164
base += tot.cnf.clauses

a,b,c,d = np.asarray(list(combinations(range(28),4)), dtype=np.int16).T
rng = random.Random(413)
pathidx = (0,8,1,7,2,6,3,5,4)
def clause(w):
    tag,*z = w
    vs = z+[z[0]] if tag==4 else [z[i] for i in pathidx]
    sign = -1 if tag==4 else 1
    cl = [sign*int(E[x,y]) for x,y in zip(vs,vs[1:])]
    for x,y in zip(z,z[1:]):
        if x<24<=y:
            cl.append(-P(y-24,x))
        elif y<24<=x:
            cl.append(P(x-24,y))
    return cl

def separate(R, ids):
    ri = np.flatnonzero(R[a,b] & R[b,c] & R[c,d] & R[a,d])
    B = np.triu(~R,1)
    D = {2:B.astype(np.int64)}
    for m in range(3,10):
        H = D[m-1]
        S = (H[::-1].cumsum(axis=0)[::-1] if m%2 else H.cumsum(axis=1))
        D[m] = B*(S-H)
    ends = D[9].ravel().cumsum()
    nr, nb = len(ri), int(ends[-1])
    out = []
    for h in (ri if nr<=100 else rng.sample(ri.tolist(),100)):
        out.append((4,ids[a[h]],ids[b[h]],ids[c[h]],ids[d[h]]))
    for rank in (range(nb) if nb<=128 else rng.sample(range(nb),128)):
        ij = int(np.searchsorted(ends,rank,side="right"))
        i,j = divmod(ij,28)
        q = rank - (int(ends[ij-1]) if ij else 0)
        vertices = [i,j]
        for m in range(9,2,-1):
            H = D[m-1]
            for t in range(i+1,j):
                weight = int(H[t,j] if m%2 else H[i,t])
                if q < weight:
                    vertices.append(t)
                    if m%2: i=t
                    else: j=t
                    break
                q -= weight
            else:
                raise AssertionError("path unranking failed")
        out.append((9,*(ids[x] for x in sorted(vertices))))
    return nr, nb, out

def certificate(R,gaps,ids):
    rr = [sum(int(R[i,j])<<(j-i-1) for j in range(i+1,28)) for i in range(28)]
    A = [[False]*28 for _ in range(28)]
    for i,j in pairs:
        A[i][j] = bool((rr[i]>>(j-i-1))&1)
    nr = n4 = nb = n9 = 0
    for i,j,k,l in combinations(range(28),4):
        n4 += 1
        nr += A[i][j] and A[j][k] and A[k][l] and A[i][l]
    for i,j,k,l,m,n,o,p,q in combinations(range(28),9):
        n9 += 1
        nb += not (A[i][q] or A[j][q] or A[j][p] or A[k][p] or
                   A[k][o] or A[l][o] or A[l][n] or A[m][n])
    edits = [(i+1,j+1) for i,j in combinations(range(24),2)
             if A[ids.index(i)][ids.index(j)] != parent(i,j)]
    print("HEX", " ".join(format(x,"x") for x in rr), flush=True)
    print("GAPS",gaps,"OLD EDITS",edits,"MC4",nr,"OF",n4,"AP9",nb,"OF",n9,flush=True)
    assert (nr,n4,nb,n9)==(0,20475,0,6906900)
    return edits

seed = np.zeros(379, dtype=bool)
cls = list(range(24))+[g-1 for g in fixed]
for i,j in pairs:
    x,y = sorted((cls[i],cls[j]))
    seed[E[i,j]] = x!=y and parent(x,y)
ids = order(fixed)
nr,nb,seedw = separate(seed[E[np.ix_(ids,ids)]],ids)
print("SEED",nr,nb,flush=True)
assert (nr,nb)==(0,12)

def run(seconds=248):
    end = time.monotonic()+seconds
    S = Solver(name="g4",bootstrap_with=base)
    seen = set()
    log = W/"witnesses.jsonl"
    if log.exists():
        for line in log.read_text().splitlines():
            w = tuple(json.loads(line))
            S.add_clause(clause(w))
            seen.add(w)
    with log.open("a",buffering=1) as f:
        def add(w, truth=None):
            cl = clause(w)
            if truth is not None:
                assert all(bool(truth[abs(v)]) != (v>0) for v in cl)
                assert w not in seen
            if w not in seen:
                S.add_clause(cl)
                seen.add(w)
                print(json.dumps(w,separators=(",",":")),file=f)
        for w in seedw:
            add(w)
        S.set_phases([i if seed[i] else -i for i in range(1,379)]+gap_assumptions(fixed))
        donefile = W/"done.jsonl"
        done = set(tuple(json.loads(x)) for x in donefile.read_text().splitlines()) if donefile.exists() else set()
        for mode, bound in [(m,k) for m,ks in (("fixed",(1,2,4,8)),("variable",(1,2))) for k in ks]:
            if (mode,bound) in done: continue
            ass = [-tot.rhs[bound]] + (gap_assumptions(fixed) if mode=="fixed" else [])
            models=0
            start=last=time.monotonic()
            while time.monotonic()<end:
                S.conf_budget(3000)
                ans=S.solve_limited(assumptions=ass)
                if ans is False:
                    print("UNSAT",mode,bound,"models",models,"witnesses",len(seen),
                          "seconds",round(time.monotonic()-start,2),flush=True)
                    with donefile.open("a") as out:
                        print(json.dumps([mode,bound]),file=out)
                    break
                if ans is True:
                    model=np.asarray(S.get_model(),dtype=np.int32)
                    truth=np.zeros(max(tot.top_id,int(np.abs(model).max()))+1,dtype=bool)
                    truth[model[model>0]]=True
                    gaps=tuple(sum(bool(truth[P(s,i)]) for i in range(24)) for s in range(4))
                    assert gaps==tuple(sorted(gaps)) and (mode!="fixed" or gaps==fixed)
                    ids=order(gaps)
                    R=truth[E[np.ix_(ids,ids)]]
                    assert sum(bool(truth[abs(v)])==(v>0) for v in mismatch)<=bound
                    nr,nb,ws=separate(R,ids)
                    models+=1
                    if not ws:
                        assert (nr,nb)==(0,0)
                        assert len(certificate(R,gaps,ids))<=bound
                        return
                    for w in ws: add(w,truth)
                if time.monotonic()-last>25:
                    print("ACTIVE",mode,bound,"models",models,"witnesses",len(seen),
                          "conflicts",S.accum_stats()["conflicts"],flush=True)
                    last=time.monotonic()
            else:
                print("UNRESOLVED",mode,bound,"models",models,"witnesses",len(seen),flush=True)
                return
    S.delete()

if __name__=="__main__":
    run()
'''
script = work / "experiment.py"
script.write_text(src)
exec(compile(src, str(script), "exec"), {"__name__":"__main__", "__file__":str(script)})
```
