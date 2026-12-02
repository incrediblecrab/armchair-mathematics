```python
from itertools import combinations
from collections import Counter
from time import monotonic
from hashlib import sha256
from pathlib import Path
import tempfile, json
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

n = 15
V = range(n)
F = (1 << n) - 1
E = [(u, v) for u in V for v in V if 1 <= abs(u-v) <= 5]
A = {e:i+1 for i,e in enumerate(E)}
G1 = [(2,7), (3,7), (3,8)]
G2 = [(14-u,14-v) for u,v in G1]
deletions = [sum(1 << i for i in s) for j in range(4) for s in combinations(V,j)]
assert len(deletions) == 576
folder = Path(tempfile.mkdtemp(prefix="two_gap_"))
print("artifacts", folder, flush=True)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def reach(rows, start, live):
    d = seen = 1 << start
    while d:
        m = 0
        for i in bits(d):
            m |= rows[i]
        d = m & live & ~seen
        seen |= d
    return seen

def crossing(L,R):
    return [A[u,v] for u,v in E if L >> u & 1 and R >> v & 1]

# Valid initial connectivity clauses; these do not restrict later separators.
prefix = set()
for s in deletions:
    live = F ^ s
    L = 0
    for i in list(bits(live))[:-1]:
        L |= 1 << i
        R = live ^ L
        prefix.add(tuple(crossing(L,R)))
        prefix.add(tuple(crossing(R,L)))
prefix = sorted(prefix,key=lambda c:(len(c),c))

def path(rows, s, t):
    parent = {s:-1}
    q = [s]
    for u in q:
        for v in bits(rows[u]):
            if v in parent:
                continue
            parent[v] = u
            if v == t:
                seq = [v]
                while seq[-1] != s:
                    seq.append(parent[seq[-1]])
                return seq[::-1]
            q.append(v)
    return None

def bypasses(rows,u,v):
    # Split each vertex into in/out nodes. Stop at four units of integral flow.
    orig = [0]*(2*n)
    for i in V:
        orig[2*i] = 1 << (2*i+1)
        if i != v:
            for j in bits(rows[i] & ~(1<<u)):
                if (i,j) != (u,v):
                    orig[2*i+1] |= 1 << (2*j)
    res = orig.copy()
    a,b = 2*u+1,2*v
    for _ in range(4):
        p = path(res,a,b)
        if p is None:
            return None
        for i,j in zip(p,p[1:]):
            res[i] ^= 1 << j
            res[j] |= 1 << i
    used = [x & ~y for x,y in zip(orig,res)]
    paths = []
    for _ in range(4):
        p = path(used,a,b)
        assert p is not None
        for i,j in zip(p,p[1:]):
            used[i] ^= 1 << j
        paths.append([u]+[j//2 for j in p[1:] if j%2 == 0])
    interiors = [i for p in paths for i in p[1:-1]]
    assert len(interiors) == len(set(interiors))
    assert all(p[0]==u and p[-1]==v and len(p)>=3 and
               all(rows[i] >> j & 1 for i,j in zip(p,p[1:])) for p in paths)
    return paths

def witness(rows,u,v):
    rr = rows.copy()
    rr[u] ^= 1 << v
    for s in deletions:
        if s.bit_count()!=3 or s & ((1<<u)|(1<<v)):
            continue
        L = reach(rr,u,F^s)
        if not (L >> v & 1):
            R = F ^ (L|s)
            assert [(i,j) for i in bits(L) for j in bits(rows[i]&R)] == [(u,v)]
            return (L,s,R)
    raise AssertionError("flow/separator mismatch")

def run(branch, seconds):
    end = monotonic()+seconds
    pool = IDPool(start_from=len(E)+1)
    cnf, audit = [], []
    X = [pool.id() for _ in V]  # X: outdegree four; complement: indegree four
    H = {e:pool.id() for e in E}
    T = {e:pool.id() for e in E}
    def atmost(xs,k):
        cnf.extend(CardEnc.atmost(list(xs),bound=k,vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    def atleast(xs,k,gate=None):
        for c in combinations(xs,len(xs)-k+1):
            cnf.append(list(c) + ([] if gate is None else [gate]))
    def low_or_high(xs,low):
        atleast(xs,4)
        atleast(xs,5,low)
        for c in combinations(xs,5):
            cnf.append([-low]+[-a for a in c])
    # Sound degree pruning without guessing the classes:
    # Each witnessed heavy edge charges (|R|-1)+(|L|-1)=10. By Lemma 2.1
    # charges at a copy use distinct nonneighbors, of which it has at most 9.
    # Thus 10h <= 9(15+z). Counting heavy arcs gives
    # h >= max(x,y)+5z+t. Here x+y+z=15, and t >= 4-z by the vertex-cover
    # cut on X->Y (both classes have >=5 vertices by Mader). These imply
    # z=0, h<=13, 4<=t<=5, max(x,y)<=9, and |A|=60+h-t<=69.
    for i in V:
        low_or_high([A[e] for e in E if e[0]==i],X[i])
        low_or_high([A[e] for e in E if e[1]==i],-X[i])
    atmost(X,9)
    atmost([-x for x in X],9)
    for (u,v),a in A.items():
        h,t = H[u,v],T[u,v]
        for w,p,q in [(h,-X[u],X[v]),(t,X[u],-X[v])]:
            cnf.extend([[-a,-p,-q,w],[-w,a],[-w,p],[-w,q]])
    atmost(H.values(),13)
    atmost(T.values(),5)
    atmost(A.values(),69)
    for e in G1:
        cnf.append([H[e] if e==G1[branch] else -A[e]])
    cnf.append([H[e] for e in G2])
    for e,f in combinations(G2,2):
        cnf.append([-A[e],-A[f]])
    cnf.extend(map(list,prefix))
    base = len(cnf)
    sol = Glucose4(bootstrap_with=cnf)
    def add(c):
        sol.add_clause(c)
        cnf.append(c)
    def exact_arc(e):
        # If e is heavy, D-e must admit a closed tail side outside <=3
        # deleted vertices. Neither side is required to be an interval.
        u,v = e
        left = [pool.id() for _ in V]
        sep = [pool.id() for _ in V]
        h = H[e]
        add([-h,left[u]])
        add([-h,-left[v]])
        add([-h,-sep[v]])
        for i in V:
            add([-left[i],-sep[i]])
        for c in CardEnc.atmost(sep,3,vpool=pool,encoding=EncType.seqcounter).clauses:
            add(c)
        for (i,j),a in A.items():
            if (i,j)!=e:
                add([-left[i],-a,left[j],sep[j]])

    models = connected = nc = nb = 0
    extras = Counter()
    seen_bad = Counter()
    exact = set()
    best = None
    status = "budget"
    while monotonic()<end:
        sol.conf_budget(3000)
        sat = sol.solve_limited()
        if sat is None:
            continue
        if not sat:
            status = "UNSAT"
            break
        pos = set(x for x in sol.get_model() if x>0)
        rows,cols = [0]*n,[0]*n
        heavy = []
        for e,a in A.items():
            u,v = e
            if a in pos:
                rows[u] |= 1 << v
                cols[v] |= 1 << u
        for u,v in E:
            if rows[u] >> v & 1 and rows[u].bit_count()>4 and cols[v].bit_count()>4:
                heavy.append((u,v))
        assert set(heavy)=={e for e in E if H[e] in pos}
        assert all(min(r.bit_count(),c.bit_count())>=4 and
                   max(r.bit_count(),c.bit_count())>=5 for r,c in zip(rows,cols))
        models += 1
        cuts = {}
        for s in deletions:
            live = F ^ s
            root = (live & -live).bit_length()-1
            L = reach(rows,root,live)
            if L!=live:
                R = live^L
            else:
                R = reach(cols,root,live)
                if R==live:
                    continue
                L = live^R
            c = tuple(crossing(L,R))
            assert not (pos & set(c))
            cuts[c] = (L,s,R)
        if cuts:
            for c,w in cuts.items():
                add(list(c))
                audit.append(["cut",w])
            nc += len(cuts)
            continue
        connected += 1
        cert, bad = {}, {}
        for e in heavy:
            pp = bypasses(rows,*e)
            if pp is None:
                cert[e] = witness(rows,*e)
            else:
                bad[e] = pp
        assert G1[branch] in cert and sum(e in cert for e in G2)==1
        extra = len(cert)-2
        extras[extra] += 1
        score = (extra,-len(bad))
        record = dict(rows=rows,heavy=len(heavy),witnesses=[
            [u+1,v+1,*w] for (u,v),w in cert.items()],
            removable=[[u+1,v+1] for u,v in bad])
        if best is None or score>best[0]:
            best = (score,record)
        if not bad:
            status = "HIT"
            break
        for e,pp in bad.items():
            ids = {A[e]}
            for p in pp:
                ids.update(A[i,j] for i,j in zip(p,p[1:]))
            add([-a for a in sorted(ids)])
            audit.append(["bypass",e,pp])
            nb += 1
            seen_bad[e] += 1
            if seen_bad[e]==2:
                exact_arc(e)
                audit.append(["exact",e])
                exact.add(e)
    sol.delete()
    stem = folder / str(branch)
    with stem.with_suffix(".cnf").open("w") as f:
        f.write(f"p cnf {pool.top} {len(cnf)}\n")
        for c in cnf:
            f.write(" ".join(map(str,c))+" 0\n")
    stem.with_suffix(".json").write_text(json.dumps(audit,separators=(",",":")))
    print(dict(first=tuple(i+1 for i in G1[branch]),status=status,models=models,
               connected=connected,extra_hist=dict(sorted(extras.items())),
               connectivity_cuts=nc,bypass_blocks=nb,exact_arcs=len(exact),
               base_clauses=base,clauses=len(cnf),
               cnf_sha256=sha256(stem.with_suffix(".cnf").read_bytes()).hexdigest(),
               best=best),flush=True)
    return status

for b in range(3):
    if run(b,76)=="HIT":
        break
```
