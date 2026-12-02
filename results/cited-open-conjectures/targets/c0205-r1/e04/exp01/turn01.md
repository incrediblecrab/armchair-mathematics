```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mader13-"))
src = r'''
from itertools import combinations, permutations
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
import json
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

N = 13
V = tuple(range(N))
ALL = (1 << N) - 1
DELS = [(s, sum(1 << i for i in s))
        for d in range(3) for s in combinations(V, d)]
assert len(DELS) == 92

def patterns():
    # Move a guaranteed matching to the diagonal. There is at most one
    # remaining edge. Canonicalize columns on their support and sort rows.
    for x, y, z, t in [(5,8,0,3), (6,7,0,3), (6,7,0,4), (6,6,1,2)]:
        m = 3-z
        base = {(i,i) for i in range(m)}
        extra = sorted({(i,j) for i in range(x) for j in range(y)} - base)
        keys = set()
        for ext in combinations(extra, t-m):
            edges = base.union(ext)
            cols = sorted({j for i,j in edges})
            key = min(tuple(sorted(
                (sum(1 << p[cols.index(j)] for a,j in edges if a == i)
                 for i in range(x)), reverse=True))
                for p in permutations(range(len(cols))))
            keys.add(key)
        for key in sorted(keys):
            yield x,y,z,t,tuple((i,x+j) for i,b in enumerate(key)
                                for j in range(y) if b >> j & 1)

def build(x,y,z,t,interface):
    X, Y = set(range(x)), set(range(x,x+y))
    O, I = sorted(set(V)-X), sorted(set(V)-Y)
    P = set(interface)
    pool = IDPool()
    F = []
    A = {(i,j):pool.id() for i in V for j in V if i != j}
    E = [(i,j) for i in O for j in I if i != j]
    def upper(lits,k):
        if len(lits) <= k: return
        if k == 0:
            F.extend([[-p] for p in lits])
        else:
            F.extend(CardEnc.atmost(lits=lits,bound=k,vpool=pool,
                                    encoding=EncType.seqcounter).clauses)
    def lower(lits,k):
        if k: upper([-p for p in lits],len(lits)-k)
    for i in sorted(X):
        for j in sorted(Y):
            F.append([A[i,j] if (i,j) in P else -A[i,j]])

    # An incident witness charges |R|-1 to its tail and |L|-1 to
    # its head, total 9. At a copy, charged sets are disjoint and
    # avoid the vertex and all its corresponding neighbors: capacity 8.
    # A leaf has capacity 7: |L|=2 forces the tail to send to its
    # companion in L, which has outdegree 3 and hence high indegree.
    # This gives the tail a second heavy arc. Dually for |R|=2.
    # Thus 9m <= 8(m+1)-f on a heavy tree with m edges and f leaves.
    copies = len(O)+len(I)
    hmax = copies - (copies+6)//7
    hmin = max(x,y)+4*z+t
    heavy = [A[e] for e in E]
    lower(heavy,hmin)
    upper(heavy,hmax)
    for i in V:
        for out,low,surplus in [(True,i in X,hmax-y-4*z-t),
                                (False,i in Y,hmax-x-4*z-t)]:
            row = [A[i,j] if out else A[j,i] for j in V if j != i]
            lower(row,3 if low else 4)
            upper(row,3 if low else 4+surplus)

    bycopy = {}
    for typ,vertices in enumerate((O,I)):
        for v in vertices:
            es = [e for e in E if e[typ] == v]
            bycopy[typ,v] = es
            inc = [A[e] for e in es]
            lo,hi = 0,4
            if hmin == hmax:
                # The only component edge sizes are (6,5) or (6,6).
                # A six-edge component is a path; a five-edge component
                # has at most three leaves.
                lo,hi = 1,(2 if copies==14 else 3)
                if (x,y)==(5,8):
                    # Imbalance 3: the path has 4 tails and 3 heads,
                    # and the five-edge tree has 4 tails and 2 heads.
                    lo,hi = (1,2) if typ==0 else (2,3)
            lower(inc,lo)
            upper(inc,hi)
    for u,w in combinations(O,2):
        for a,b in combinations(I,2):
            cyc = [(u,a),(w,a),(u,b),(w,b)]
            if all(e in A for e in cyc):
                F.append([-A[e] for e in cyc])

    # Lex leaders for permutations that preserve the fixed interface.
    # All leaders use the SAME full arc ordering, so simultaneous
    # imposition retains the lexicographically greatest orbit element.
    order = E + [e for e in A if e not in set(E)]
    def leader(swaps):
        perm = list(V)
        for i,j in swaps: perm[i],perm[j] = perm[j],perm[i]
        assert {(perm[i],perm[j]) for i,j in P} == P
        prev = None
        seen = set()
        for i,j in order:
            a,b = A[i,j],A[perm[i],perm[j]]
            if a==b or (b,a) in seen: continue
            seen.add((a,b))
            g = [] if prev is None else [-prev]
            F.append(g+[a,-b])
            nxt = pool.id()
            F.append(g+[a,nxt])
            F.append(g+[-b,nxt])
            prev = nxt
    for side in (sorted(X),sorted(Y)):
        groups = {}
        for v in side:
            sig = tuple(sorted(j for i,j in P if i==v)) if v in X else \
                  tuple(sorted(i for i,j in P if j==v))
            groups.setdefault(sig,[]).append(v)
        for g in groups.values():
            for a,b in zip(g,g[1:]): leader([(a,b)])
    singles = sorted((i,j) for i,j in P if
                     sum(a==i for a,b in P)==sum(b==j for a,b in P)==1)
    for (a,b),(c,d) in zip(singles,singles[1:]): leader([(a,c),(b,d)])

    L,R = {},{}
    charges = {key:[] for key in bycopy}
    for e in E:
        u,v = e
        av = A[e]
        W = [w for w in V if w not in e]
        l,r,s = ({w:pool.id() for w in W} for _ in range(3))
        for w in W:
            a,b,c = l[w],r[w],s[w]
            F.extend([[-av,a,b,c],[-a,-b],[-a,-c],[-b,-c],
                      [-a,av],[-b,av],[-c,av]])
        upper(list(s.values()),2)
        for w in W:
            F.append([-av]+[s[p] for p in W if p!=w])
        L[e] = dict(l, **{})
        R[e] = dict(r, **{})
        L[e][u] = R[e][v] = av
        for p,lp in L[e].items():
            for q,rq in R[e].items():
                if p!=q and (p,q)!=e:
                    F.append([-lp,-rq,-A[p,q]])

        # In fact both sides have size >=3 even at nonleaves. If a
        # tail has another heavy arc, its other head-side charge is >=1
        # (a heavy head cannot be a singleton). Hence the first charge
        # is <=7. The leaf argument handles the remaining tails.
        counters = []
        for vals,key in [(list(l.values()),(1,v)),(list(r.values()),(0,u))]:
            with ITotalizer(lits=vals,ubound=7,top_id=pool.top) as tot:
                pool.top = tot.top_id
                F.extend(tot.cnf.clauses)
                bits = list(tot.rhs)
            F.append([-bits[7]])
            for b in bits[:7]: F.append([-b,av])
            for b in bits[:2]: F.append([-av,b])
            charges[key].extend(bits[:7])
            counters.append(bits)
        a,b = counters
        for j in range(3,8):
            F.extend([[-av,a[j-1],b[9-j]],[-a[j-1],-b[9-j]]])
    for (typ,v),es in bycopy.items():
        for w in V:
            vals = [(R if typ==0 else L)[e].get(w) for e in es]
            for a,b in combinations([p for p in vals if p],2):
                F.append([-a,-b])
        deg = [A[v,j] if typ==0 else A[j,v] for j in V if j!=v]
        upper(charges[typ,v],8)
        upper(charges[typ,v]+deg,12)
    return F,A,E,pool.top,(hmin,hmax)

def reach(rows,live,start):
    got = front = 1 << start
    while front:
        b = front & -front
        front ^= b
        add = rows[b.bit_length()-1] & live & ~got
        got |= add
        front |= add
    return got

def rupcheck(F,trace,deadline):
    # Deletions can be ignored in a DRUP check: the retained clause
    # database is stronger. Only accept additions verified by propagation.
    with Minisat22(bootstrap_with=F) as ck:
        for n,line in enumerate(trace):
            if n%256==0 and monotonic()>deadline: return "CHECK TIMEOUT"
            if line.startswith("d "): continue
            c = list(map(int,line.split()))
            if not c or c[-1]!=0: return f"BAD PROOF FORMAT {n}"
            c.pop()
            ok,_ = ck.propagate(assumptions=[-p for p in c])
            if ok: return f"NOT VERIFIED RUP step {n}"
            if not c: return f"CHECKED UNSAT ({n+1} trace lines through empty)"
            ck.add_clause(c)
    return "NO EMPTY CLAUSE"

def run(idx,pat,work,seconds=25):
    x,y,z,t,P = pat
    F,A,E,nv,hbounds = build(*pat)
    slug = work / f"p{idx}"
    def savecnf():
        with slug.with_suffix(".cnf").open("w") as f:
            f.write(f"p cnf {nv} {len(F)}\n")
            for c in F: f.write(" ".join(map(str,c))+" 0\n")
    sage = [(i,j-x) for i,j in P]
    print(f"P{idx} {(x,y,z,t)} localXY={sage} h={hbounds} "
          f"vars={nv} clauses={len(F)}",flush=True)
    savecnf()
    cutlog = []
    calls = 0
    deadline = monotonic()+seconds
    with Glucose4(bootstrap_with=F,with_proof=True) as sat:
        while monotonic()<deadline:
            calls += 1
            timer = Timer(max(.001,deadline-monotonic()),sat.interrupt)
            timer.start()
            try:
                status = sat.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            if status is None: break
            if not status:
                trace = sat.get_proof() or []
                if not trace or trace[-1].strip()!="0": trace.append("0")
                proof = ("\n".join(trace)+"\n").encode()
                slug.with_suffix(".drup").write_bytes(proof)
                savecnf()
                result = rupcheck(F,trace,monotonic()+9)
                print(f"P{idx} {result}; calls={calls} cuts={len(cutlog)} "
                      f"proof_sha256={sha256(proof).hexdigest()}",flush=True)
                return
            model = set(p for p in sat.get_model() if p>0)
            rows,back = [0]*N,[0]*N
            for (i,j),a in A.items():
                if a in model:
                    rows[i] |= 1<<j
                    back[j] |= 1<<i
            bad = {}
            checks = []
            for S,sm in DELS:
                live = ALL^sm
                start = (live & -live).bit_length()-1
                f,b = reach(rows,live,start),reach(back,live,start)
                checks.append((S,f,b))
                for left,right in [(f,live^f),(live^b,b)]:
                    if left and right: bad[left,right] = sm
            if bad:
                for (left,right),sm in bad.items():
                    c = [a for (i,j),a in A.items()
                         if left>>i&1 and right>>j&1]
                    assert c and not any(p in model for p in c)
                    sat.add_clause(c)
                    F.append(c)
                    cutlog.append((sm,left,right))
                slug.with_suffix(".cuts.json").write_text(json.dumps(cutlog))
                continue

            deg = [(back[i].bit_count(),rows[i].bit_count()) for i in V]
            assert all(min(p)>=3 and p!=(3,3) for p in deg)
            assert all((dout==3)==(i<x) and (din==3)==(x<=i<x+y)
                       for i,(din,dout) in enumerate(deg))
            cert = []
            for (u,v),a in A.items():
                if a not in model or deg[u][1]==3 or deg[v][0]==3: continue
                rr = rows.copy()
                rr[u] ^= 1<<v
                for S,sm in DELS:
                    if len(S)!=2 or u in S or v in S: continue
                    live = ALL^sm
                    l = reach(rr,live,u)
                    if l>>v&1: continue
                    r = live^l
                    assert [(i,j) for i in V if l>>i&1 for j in V
                            if r>>j&1 and rows[i]>>j&1] == [(u,v)]
                    cert.append((u,v,l,sm,r))
                    break
                else:
                    raise AssertionError(("removable heavy arc",u,v))
            result = dict(outgoing=rows,degree_in_out=deg,
                          deletion_forward_reverse=checks,heavy_L_S_R=cert)
            slug.with_suffix(".solution.json").write_text(json.dumps(result))
            print("CERTIFIED COUNTEREXAMPLE",json.dumps(result),flush=True)
            return
        print(f"P{idx} TIMEOUT, not excluded; calls={calls} "
              f"cuts={len(cutlog)} conflicts={sat.accum_stats()['conflicts']}",
              flush=True)
        if cutlog: savecnf()

if __name__=="__main__":
    work = Path(__file__).parent
    pats = list(patterns())
    print("directory",work,"pattern count",len(pats),flush=True)
    (work/"patterns.json").write_text(json.dumps(pats))
    assert len(pats)==7
    for idx,pat in enumerate(pats): run(idx,pat,work)
'''
script = work / "experiment.py"
script.write_text(src)
exec(compile(src, str(script), "exec"), {"__name__":"__main__", "__file__":str(script)})
```
