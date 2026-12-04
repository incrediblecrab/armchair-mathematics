```python
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import gzip, hashlib, json, tempfile, time
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose3, Minisat22

def cases():
    for s in range(4, 9):
        for d in range(1, 9):
            for ab in range(2):
                for a in range(s + 1):
                    for b in range(min(a, s-a) + 1):
                        J = ([(0, 1)] if ab else []) + [
                            (v, 2+i) for i in range(s) for v in (0, 1)
                            if ((i < a or i >= a+b) if v == 0 else i >= a)]
                        deg = [sum(v in e for e in J) for v in range(s+2)]
                        if min(deg) and max(deg) <= d and max(deg) < len(J):
                            yield (s,d,ab,0,a,b,s-a-b), J

def encode(key, J):
    s,d = key[:2]
    C = list(range(s+2))
    R = list(range(s+2,s+2+d))
    root = s+d+2
    V = range(root+1)
    pairs = list(combinations(V,2))
    pool, cnf = IDPool(), []
    fixed = set(J) | {(i,root) for i in R}
    E = {e: True if e in fixed else
         pool.id() if e[1] in R else False for e in pairs}
    assert sum(type(x) is int for x in E.values()) == d*(s+2)+comb(d,2)
    assert all(any(v in e for e in fixed) for v in V)

    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            cnf.append([x for x in xs if x is not False])
    def merge(A,B):
        if not A or not B:
            return A+B
        T = [pool.id() for _ in range(len(A)+len(B))]
        for i in range(len(A)+1):
            for j in range(len(B)+1):
                if i+j:
                    add(-A[i-1] if i else False,-B[j-1] if j else False,T[i+j-1])
                if i+j < len(T):
                    add(A[i] if i<len(A) else False,B[j] if j<len(B) else False,-T[i+j])
        return T
    def total(xs):
        if len(xs) <= 1:
            return xs
        i = len(xs)//2
        return merge(total(xs[:i]),total(xs[i:]))
    def combine(totals):
        if len(totals) == 1:
            return totals[0]
        i = len(totals)//2
        return merge(combine(totals[:i]),combine(totals[i:]))
    def ge(A,B,k):
        for j in range(len(B)+1):
            if j+k > 0:
                add(-B[j-1] if j else False,A[j+k-1] if j+k<=len(A) else False)

    # Root-edge witness: d-1 other rows are forced. Its remaining two
    # deletions must pick one endpoint of each of these disjoint J-edges.
    match = next((e,f) for e,f in combinations(J,2) if set(e).isdisjoint(f))
    for i in R:
        W = dict.fromkeys(C,False)
        for u,v in match:
            z = pool.id()
            W[u],W[v] = z,-z
        for u,v in J:
            add(W[u],W[v])
        for v in C:
            add(-E[v,i],W[v])

    totals = []
    for v in C:
        f = total([E[v,i] for i in R])
        cap = d-sum(v in e for e in J)
        if cap < d:
            add(-f[cap])
        totals.append(f[:cap])
    q = combine(totals)
    absent = {(i,j):-E[i,j] for i,j in combinations(R,2)}
    for i in R:
        ge(total([x for e,x in absent.items() if i in e]),
           total([E[v,i] for v in C]),0)
    ge(q,total(list(absent.values())),d+2-len(J))

    # Every remaining possible edge gets its own deletion witness.
    # Only deletions forced by a FIXED incident edge are substituted.
    for e,active in E.items():
        if active is False or root in e:
            continue
        ends = set(e)
        forced = {z for f in fixed if f!=e and ends.intersection(f)
                  for z in f if z not in ends}
        cap = d+1-len(forced)
        if cap < 0:
            add(neg(active))
            continue
        W = {v:pool.id() for v in V if v not in ends and v not in forced}
        if cap < len(W):
            cnf.extend(CardEnc.atmost(list(W.values()),cap,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
        for f,present in E.items():
            if f!=e and present is not False and not forced.intersection(f):
                u,v = f
                add(neg(active),neg(present),W.get(u,False),W.get(v,False))
    return cnf,E

def refute(cnf,budget):
    with Glucose3(bootstrap_with=cnf,with_proof=True) as g:
        g.conf_budget(budget)
        ans = g.solve_limited()
        conflicts = g.accum_stats()["conflicts"]
        if ans is not False:
            return ans, g.get_model() if ans else None, conflicts
        raw = g.get_proof() or []
    proof = []
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in list(raw)+["0"]:
            if line.startswith("d "):
                continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            assert not ck.propagate(assumptions=[-x for x in c])[0], ("non-RUP",c)
            proof.append(c)
            if not c:
                return False,proof,conflicts
            ck.add_clause(c)
    raise AssertionError("no checked empty clause")

def audit_model(key,F):
    s,d = key[:2]
    m,n = d+3,s+d+3
    F = set(F)
    def copy(edges,k):
        adj = [set(range(n))-{v} for v in range(n)]
        for x,y in edges:
            adj[x].remove(y)
            adj[y].remove(x)
        def path(P,remaining):
            if len(P)==k:
                return P
            for v in sorted(remaining & adj[P[-1]]):
                ans = path(P+[v],remaining-{v})
                if ans is not None:
                    return ans
        for Q in combinations(range(n),s):
            if any(y not in adj[x] for x,y in combinations(Q,2)):
                continue
            W = set.intersection(*(adj[v] for v in Q))
            if len(W)>=k:
                for v in sorted(W):
                    P = path([v],W-{v})
                    if P is not None:
                        return Q,P
    print("SAT graph: s,d,n,F =",s,d,n,sorted(F),flush=True)
    for k in range(3,m+1):
        a = k if k<=5 else 3*2**(k//2-1)-2 if k%2==0 else 2**(k//2+1)-2
        if m<a:
            continue
        sat = (m//2 if k==3 else (m//2 if m%2==0 else (m+3)//2) if k==4
               else (5*m+1)//6 if k==5 else m-m//a)
        threshold = comb(m,2)-sat+1
        if len(F)<threshold:
            print("k, required complement edges, actual:",k,threshold,len(F))
            continue
        before = copy(F,k)
        if before is not None:
            print("Not free:",k,before)
            continue
        repairs = [(e,copy(F-{e},k)) for e in sorted(F)]
        failed = [e for e,w in repairs if w is None]
        if failed:
            print("Unsaturated:",k,"failed additions:",failed)
        else:
            print("COUNTEREXAMPLE:",k,s,n,sorted(F),"repairs:",repairs,flush=True)

allcases = dict(cases())
assert len(allcases)==459
previous = Path("/tmp/t2-direct-fa1mc39b/direct-1200-1796343385215511206.jsonl.gz")
covered = set()
if previous.is_file():
    digest = hashlib.sha256()
    with gzip.open(previous,"rb") as fp:
        for line in fp:
            digest.update(line)
            key,ch,proof = json.loads(line)
            assert proof[-1]==[] and tuple(key) not in covered
            covered.add(tuple(key))
    assert digest.hexdigest()=="5417f2e9c82725df39cc90f5c16586147bb1bac90d2b7e47914c4e66694e1eef"
    assert len(covered)==451 and covered<=allcases.keys()

out = Path(tempfile.mkdtemp(prefix="t2-direct-finish-"))/"cnfs-and-rup.jsonl.gz"
print("Previously checked direct proofs available:",len(covered),flush=True)
print("New self-contained CNF/RUP archive:",out,flush=True)
hard_cells = {(4,7),(5,8),(6,7),(6,8),(7,7),(7,8),(8,8)}
keys = sorted(allcases.keys()-covered,key=lambda k:(k[:2] not in hard_cells,k))
digest = hashlib.sha256()
start = time.monotonic()
new = steps = maxconf = 0
unknown = []
with gzip.open(out,"wb",compresslevel=1) as fp:
    for key in keys:
        if time.monotonic()-start > 225:
            break
        cnf,E = encode(key,allcases[key])
        ans,result,conf = refute(cnf,80000)
        maxconf = max(maxconf,conf)
        if ans is None:
            unknown.append((key,conf))
            print("Budget reached:",key,conf,flush=True)
            continue
        if ans is True:
            pos = {x for x in result if x>0}
            audit_model(key,[e for e,x in E.items() if x is True or type(x) is int and x in pos])
            continue
        line = (json.dumps([key,cnf,result],separators=(",",":"))+"\n").encode()
        digest.update(line)
        fp.write(line)
        covered.add(key)
        new += 1
        steps += len(result)
        if len(keys)<=8 or conf>8000 or new%100==0:
            print("Checked:",key,"conflicts:",conf,"RUP additions:",len(result),flush=True)
remaining = sorted(allcases.keys()-covered)
print("New direct refutations:",new,"RUP additions:",steps,"max conflicts:",maxconf)
print("Cumulative direct refutations:",len(covered),"/ 459")
print("Unresolved keys:",remaining)
print("Archive SHA256 (uncompressed):",digest.hexdigest())
print("Seconds:",round(time.monotonic()-start,2))
```
