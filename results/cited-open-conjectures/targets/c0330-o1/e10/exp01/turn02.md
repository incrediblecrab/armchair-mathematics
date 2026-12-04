```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import tempfile, json, gzip, hashlib, time
from pysat.solvers import Glucose3, Minisat22

out = Path(tempfile.mkdtemp(prefix="t2-incidence-"))
print("Certificate directory:", out, flush=True)

def pending_shapes():
    for s in range(4, 9):
        for d in range(1, 9):
            for ab in range(2):
                for a in range(s + 1):
                    for b in range(min(a, s-a) + 1):
                        key = (s,d,ab,0,a,b,s-a-b)
                        J = [(0,1)] if ab else []
                        for i in range(s):
                            if i < a or i >= a+b:
                                J.append((0,2+i))
                            if i >= a:
                                J.append((1,2+i))
                        deg = [sum(v in e for e in J) for v in range(s+2)]
                        if min(deg) and max(deg) <= d and max(deg) < len(J):
                            yield key, tuple(J), deg

@lru_cache(None)
def tau(E):
    if not E:
        return 0
    return 1 + min(tau(tuple(e for e in E if v not in e)) for v in E[0])

def avoiding(E, ends):
    forced = {v for e in E if set(e) & ends for v in e if v not in ends}
    assert all(not set(e) <= ends for e in E)
    return len(forced) + tau(tuple(e for e in E if not (set(e) & forced)))

def core(key,J,deg):
    s,d = key[:2]
    C = range(s+2)
    h = len(J)
    p = [avoiding(J,{v}) for v in C]
    # At a root edge there are precisely two deletion slots in J.
    eligible = [1 + tau(tuple(e for e in J if v not in e)) <= 2 for v in C]
    mandatory = [v for v in C if p[v] > 2]
    assert len(mandatory) <= 2 and all(eligible[v] for v in mandatory)
    A = [0]*len(C)
    for e in J:
        t = avoiding(tuple(z for z in J if z != e), set(e))
        # If t>=2 the root alone cannot make up the column deficit.
        # At least t surviving rows form a clique of missing row edges,
        # all among the rows that miss each endpoint of e in F.
        if t >= 2:
            for v in e:
                A[v] = max(A[v], t)

    cnf = []
    top = 0
    def new():
        nonlocal top
        top += 1
        return top

    # f[v][i-1] means at least i rows adjacent to column v.
    # These are projected counts, not prescribed neighborhoods of any row.
    f = [[new() for i in range(d-deg[v] if eligible[v] else 0)] for v in C]
    for F in f:
        cnf.extend([x,-y] for x,y in zip(F,F[1:]))

    def sorted_bits(bits):
        S = []
        for x in bits:
            T = []
            for y in S:
                hi,lo = new(),new()
                cnf.extend(([-x,hi],[-y,hi],[x,y,-hi],
                            [x,-lo],[y,-lo],[-x,-y,lo]))
                T.append(hi)
                x = lo
            S = T+[x]
        return S

    def upper(S,k):
        if k < 0:
            cnf.append([])
        elif k < len(S):
            cnf.append([-S[k]])

    Q = sorted_bits([x for F in f for x in F])
    upper(Q,2*d)
    upper(sorted_bits([x for v in C if v not in mandatory for x in f[v]]),
          d*(2-len(mandatory)))

    def lower(k,guard):
        if k > 0:
            cnf.append(guard + ([Q[k-1]] if k <= len(Q) else []))

    # Write b for the number of missing row-row edges of F and q=sum f.
    # e(F)=C(d+1,2)+h+q-b, so b<=q-(d+2-h).
    # Delta(F)<=d gives 2b>=q by summing degrees at rows.
    base = d+2-h
    lower(2*base,[])
    for v in C:
        L = p[v]-1
        # For a row i adjacent to v, its witness excludes the root,
        # deletes >=p[v] columns, and retains >=L other rows. They
        # form a missing-edge clique and each supplies an i-to-nonneighbor
        # missing edge. Those incidences are distinct across marked rows.
        for j in range(len(f[v])+1):
            guard = [-f[v][j-1]] if j else []
            a = max(A[v], L if j else 0)
            if j+a > d:
                cnf.append(guard)
            lower(base + comb(a,2) + j*L,guard)
    return cnf, [p,eligible,mandatory,A]

def solve_checked(cnf):
    with Glucose3(bootstrap_with=cnf, with_proof=True) as g:
        if g.solve():
            return None
        raw = g.get_proof() or []
    if [] in cnf:
        return [[]]
    proof = []
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in list(raw)+["0"]:
            if line.startswith("d "):
                continue
            nums = list(map(int,line.split()))
            assert nums[-1] == 0
            c = nums[:-1]
            assert not ck.propagate(assumptions=[-x for x in c])[0], c
            proof.append(c)
            if not c:
                return proof
            ck.add_clause(c)
    raise AssertionError("missing checked empty clause")

start = time.monotonic()
digest = hashlib.sha256()
counts = Counter()
rest = []
nsteps = 0
with gzip.open(out/"incidence-cores-and-rup.jsonl.gz","wt",compresslevel=2) as fp:
    for key,J,deg in pending_shapes():
        cnf, data = core(key,J,deg)
        proof = solve_checked(cnf)
        if proof is None:
            rest.append(key)
        else:
            counts[key[:2]] += 1
            nsteps += len(proof)
            line = json.dumps([key,data,cnf,proof],separators=(",",":"))+"\n"
            fp.write(line)
            digest.update(line.encode())
assert sum(counts.values()) + len(rest) == 459
(out/"pending.json").write_text(json.dumps(rest))
print("Verified incidence-core UNSAT:",sum(counts.values()),"RUP additions:",nsteps)
print("Uncompressed certificate SHA256:",digest.hexdigest())
print("Remaining (s,d,ab,neither,a-only,b-only,both):",len(rest))
print(rest)
print("Seconds:",round(time.monotonic()-start,2))
```
