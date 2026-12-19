```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="t2-direct-"))
src = r'''
from itertools import combinations
from math import comb
from collections import Counter
from pathlib import Path
import gzip, hashlib, json, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose3, Minisat22

def shapes():
    for s in range(4,9):
        for d in range(1,9):
            for ab in range(2):
                for a in range(s+1):
                    for b in range(min(s-a,a)+1):
                        key = (s,d,ab,0,a,b,s-a-b)
                        J = ([(0,1)] if ab else []) + [
                            (v,2+i) for i in range(s) for v in (0,1)
                            if (i<a or i>=a+b if v==0 else i>=a)]
                        deg = [sum(v in e for e in J) for v in range(s+2)]
                        if min(deg) and max(deg)<=d and max(deg)<len(J):
                            yield key, J

def direct(key,J):
    s,d = key[:2]
    C = list(range(s+2))
    R = list(range(s+2,s+2+d))
    root = s+d+2
    V = list(range(root+1))
    pairs = list(combinations(V,2))
    pool, cnf = IDPool(), []
    new = pool.id
    fixed = set(J) | {(i,root) for i in R}
    E = {e:(True if e in fixed else
            new() if e[0] in R and e[1] in R or e[0] in C and e[1] in R
            else False) for e in pairs}
    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            cnf.append([x for x in xs if x is not False])
    def atmost(xs,k):
        if k<0:
            add()
        elif k<len(xs):
            cnf.extend(CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def unary(xs):
        if len(xs)<2:
            return list(xs)
        mid = len(xs)//2
        return merge(unary(xs[:mid]),unary(xs[mid:]))
    def merge(A,B):
        if not A or not B:
            return A+B
        T = [new() for _ in range(len(A)+len(B))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if i+j:
                    add(-A[i-1] if i else False,-B[j-1] if j else False,T[i+j-1])
                if i+j<len(T):
                    add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-T[i+j])
        return T
    def ge(A,B,k):
        # Both arguments are unary totals. Enforce |A| >= |B| + k.
        for j in range(len(B)+1):
            if j+k>0:
                add(-B[j-1] if j else False,A[j+k-1] if j+k<=len(A) else False)

    # Root witnesses: d-1 other rows are forced. Two disjoint fixed
    # J-edges use both remaining deletions, one endpoint from each.
    # This encodes the choices as two Boolean variables, not row masks.
    match = next(((f,g) for f,g in combinations(J,2) if set(f).isdisjoint(g)),None)
    assert match is not None  # Verified separately for every pending J.
    for i in R:
        W = dict.fromkeys(C,False)
        for u,v in match:
            z = new()
            W[u],W[v] = z,-z
        for u,v in J:
            add(W[u],W[v])
        for v in C:
            add(-E[v,i],W[v])

    # All row-row and row-column edges are named, including ones the
    # witness clauses may later force. No row symmetry breaking.
    fs = []
    for v in C:
        xs = [E[v,i] for i in R]
        f = unary(xs)
        cap = d-sum(v in e for e in J)
        if cap<len(f):
            add(-f[cap])
        fs.append(f[:cap])
    def join_totals(F):
        if len(F)==1:
            return F[0]
        m=len(F)//2
        return merge(join_totals(F[:m]),join_totals(F[m:]))
    q = join_totals(fs)
    absent = {(i,j):-E[i,j] for i,j in combinations(R,2)}
    for i in R:
        ge(unary([x for e,x in absent.items() if i in e]),
           unary([E[v,i] for v in C]),0)
    ge(q,unary(list(absent.values())),d+2-len(J))
    # No isolates: all rows touch the root, root has degree d, and
    # every column in the 459 remaining shards already touches J.
    assert all(any(v in f for f in fixed) for v in V)

    for x,y in pairs:
        active = E[x,y]
        if active is False or y==root:
            continue
        forced = {z for f in fixed if f!=(x,y) and (x in f or y in f)
                  for z in f if z not in (x,y)}
        if len(forced)>d+1:
            add(neg(active))
            continue
        free = [z for z in V if z not in forced and z not in (x,y)]
        W = {v:new() for v in free}
        atmost(list(W.values()),d+1-len(forced))
        for (u,v),present in E.items():
            if (u,v)==(x,y) or present is False or u in forced or v in forced:
                continue
            add(neg(active),neg(present),W.get(u,False),W.get(v,False))
    return cnf,E

def refute(cnf,budget):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as g:
        g.conf_budget(budget)
        ans=g.solve_limited()
        if ans is not False:
            return ans,(g.get_model() if ans else None),g.accum_stats()['conflicts']
        raw=g.get_proof() or []
        conflicts=g.accum_stats()['conflicts']
    proof=[]
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in list(raw)+["0"]:
            if line.startswith("d "):
                continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-x for x in row])[0], ("not RUP",row)
            proof.append(row)
            if not row:
                return False,proof,conflicts
            ck.add_clause(row)
    raise AssertionError("no checked contradiction")

def run(work,budget,seconds):
    start=time.monotonic()
    work=Path(work)
    solved=set()
    for p in work.glob("direct-*.jsonl.gz"):
        with gzip.open(p,"rt") as fp:
            for line in fp:
                solved.add(tuple(json.loads(line)[0]))
    cases=list(shapes())
    assert len(cases)==459 and len({k for k,J in cases})==459
    hist=Counter()
    steps=hardest=0
    digest=hashlib.sha256()
    output=work/("direct-%d-%d.jsonl.gz"%(budget,time.time_ns()))
    with gzip.open(output,"wt",compresslevel=2) as fp:
        for key,J in cases:
            if key in solved:
                continue
            if time.monotonic()-start>seconds:
                break
            cnf,E=direct(key,J)
            ans,result,conf=refute(cnf,budget)
            hardest=max(hardest,conf)
            if ans is True:
                pos={x for x in result if x>0}
                edges=[e for e,x in E.items() if x is True or type(x) is int and x in pos]
                print("SAT",key,edges,flush=True)
                break
            if ans is None:
                hist["budget"]+=1
                continue
            solved.add(key)
            hist["verified"]+=1
            steps+=len(result)
            ch=hashlib.sha256(json.dumps(cnf,separators=(",",":")).encode()).hexdigest()
            line=json.dumps([key,ch,result],separators=(",",":"))+"\n"
            fp.write(line)
            digest.update(line.encode())
    remaining=[k for k,J in cases if k not in solved]
    (work/"pending.json").write_text(json.dumps(remaining))
    print("New:",dict(hist),"checked RUP additions:",steps,"max conflicts:",hardest)
    print("Cumulative direct refutations:",len(solved),"remaining:",len(remaining))
    print("Remaining (s,d) counts:",sorted(Counter(k[:2] for k in remaining).items()))
    print("Proof stream:",output,"SHA256 (uncompressed):",digest.hexdigest())
    print("Seconds:",round(time.monotonic()-start,2),flush=True)
'''
(work/"direct.py").write_text(src)
print("Generator and proof directory:", work, flush=True)
exec(compile(src,str(work/"direct.py"),"exec"))
run(work, 1200, 235)
```
