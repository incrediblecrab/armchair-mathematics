```python
from pathlib import Path
import tempfile, runpy

root = Path(tempfile.mkdtemp(prefix="cut310-", dir=".")).resolve()
driver = root / "search.py"
driver.write_text(r'''
from pathlib import Path
from itertools import combinations, product, zip_longest
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, prod
from threading import Timer
import gzip, hashlib, json, os, time
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

ROOT = Path(__file__).resolve().parent
PROFILES = [(4,6,3,9), (5,5,3,8), (5,5,3,9), (5,5,4,9)]
V = range(10)
E = [(u,v) for u in V for v in V if u != v]
def bit(u,v): return 1 << (10*u+v)
def var(u,v): return 10*u+v+1

# Enumerate colored heavy forests, not light graphs. In particular no
# matching condition, or other prescribed light-arc shape, is imposed.
@lru_cache(None)
def trees(n):
    ans = {}
    for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        base = nx.bipartite.color(g)
        centers = nx.center(g)
        for flip in (0,1):
            c = {u: base[u]^flip for u in g}
            r = centers[0] if len(centers)==1 else next(u for u in centers if not c[u])
            def rooted(u, parent):
                subs = [rooted(v,u) for v in g[u] if v != parent]
                keys = [k for k,a in subs]
                key = str(c[u])+"("+''.join(sorted(keys))+")"
                aut = prod(a for k,a in subs)*prod(factorial(i) for i in Counter(keys).values())
                return key, aut
            key,aut = rooted(r,None)
            ans[key] = (key,aut,c,tuple(g.edges()))
    return tuple(ans.values())

def T(a,b):
    if a+b==1: return 1
    return a**(b-1)*b**(a-1) if a and b else 0

@lru_cache(None)
def forests(p,q,h):
    sizes = [(10,)] if h==9 else [(i,10-i) for i in range(1,6)]
    reps = {}
    for sz in sizes:
        for cs in product(*(trees(n) for n in sz)):
            key = tuple(sorted(x[0] for x in cs))
            if key in reps: continue
            P = [(i,u) for i,(_,_,c,_) in enumerate(cs) for u in c if c[u]==0]
            Q = [(i,u) for i,(_,_,c,_) in enumerate(cs) for u in c if c[u]==1]
            if (len(P),len(Q)) != (p,q): continue
            idx = {x:i for i,x in enumerate(P+Q)}
            H = []
            for i,(_,_,c,edges) in enumerate(cs):
                for a,b in edges:
                    u,v = (a,b) if c[a] else (b,a)
                    H.append((idx[i,u],idx[i,v]))
            aut = prod(x[1] for x in cs)*prod(factorial(z) for z in Counter(key).values())
            w,rem = divmod(factorial(p)*factorial(q),aut)
            assert rem==0 and len(H)==h
            reps[key] = (tuple(sorted(H)),w)
    labeled = sum(w for H,w in reps.values())
    expected = T(p,q) if h==9 else sum(
        comb(p,a)*comb(q,b)*T(a,b)*T(p-a,q-b)
        for a in range(p+1) for b in range(q+1) if 0<a+b<10
    )//2
    assert labeled==expected, (p,q,h,labeled,expected)
    return tuple(sorted(reps.values()))

def literals(mask):
    ans = []
    while mask:
        b = mask & -mask
        ans.append(b.bit_length())
        mask ^= b
    return tuple(ans)

@lru_cache(None)
def cuts(p):
    hm = sum(bit(u,v) for u in range(p,10) for v in range(p))
    ans = []
    for S in combinations(V,2):
        vs = [v for v in V if v not in S]
        for n in range(1,8):
            for a in combinations(vs,n):
                b = [v for v in vs if v not in a]
                x = sum(bit(u,v) for u in a for v in b)
                ans.append((x&hm,x&~hm,literals(x&~hm),
                            sum(1<<u for u in a),sum(1<<v for v in b)))
    assert len(ans)==45*254
    return ans

def formula(profile,H):
    p,q,l,h = profile
    H = set(H)
    heavy = {(u,v) for u in range(p,10) for v in range(p)}
    hm = sum(bit(u,v) for u,v in H)
    free = set(E)-heavy
    F = [[var(u,v) if (u,v) in H else -var(u,v)] for u,v in sorted(heavy)]
    card = CardEnc.equals(lits=[var(u,v) for u in range(p) for v in range(p,10)],
                          bound=l,top_id=100,encoding=EncType.seqcounter)
    F.extend(card.clauses)
    top = card.nv
    def fresh():
        nonlocal top
        top += 1
        return top

    # High indegrees on P sum to 3p+h-l; high outdegrees on Q to 3q+h-l.
    margins = []
    block_bounds = defaultdict(list)
    for u in V:
        for out in (True,False):
            incident = [(a,b) for a,b in E if (a if out else b)==u]
            known = sum(e in H for e in incident)
            unknown = [e for e in incident if e in free]
            low = (u<p)==out
            lower = (3 if low else 4)-known
            upper = (3 if low else 4+h-l-(p if u<p else q))-known
            xs = [var(*e) for e in unknown]
            if lower>len(xs) or upper<0:
                F.append([])
            else:
                if lower>0: F.extend(combinations(xs,len(xs)-lower+1))
                if upper<len(xs): F.extend(tuple(-i for i in z) for z in combinations(xs,upper+1))
            um = sum(bit(*e) for e in unknown)
            margins.append((um,len(xs)-lower))
            internal = sum(bit(a,b) for a,b in unknown if (a<p)==(b<p))
            block_bounds[u<p,out].append((internal,upper))

    # If all unknown crossings are absent, do the available arcs even
    # permit the degree floors and the required internal block totals?
    def possible(x):
        if any((x&m).bit_count()>t for m,t in margins): return False
        for (inP,out),bounds in block_bounds.items():
            need = 3*(p if inP else q)-l
            if sum(min(t,(m&~x).bit_count()) for m,t in bounds)<need: return False
        return True

    W = {e:[] for e in sorted(H)}
    for kh,x,xs,A,B in cuts(p):
        crossed = kh&hm
        if not crossed:
            F.append(xs)
        elif crossed.bit_count()==1 and possible(x):
            e = divmod(crossed.bit_length()-1,10)
            w = fresh()
            W[e].append((w,A,B))
            F.extend((-w,-i) for i in xs)
    for opts in W.values():
        F.append([w for w,A,B in opts])

    # Lemma 2.1 permits simultaneous witnesses disjoint on the tail
    # sides at a common head, and on the head sides at a common tail.
    for common_head in (True,False):
        groups = defaultdict(list)
        for e in W: groups[e[1 if common_head else 0]].append(e)
        for es in groups.values():
            if len(es)<2: continue
            for z in V:
                uses = []
                for e in es:
                    ws = [w for w,A,B in W[e] if (A if common_head else B)&(1<<z)]
                    if not ws: continue
                    if len(ws)==1: uses.append(ws[0])
                    else:
                        t = fresh()
                        F.extend((-w,t) for w in ws)
                        uses.append(t)
                F.extend((-a,-b) for a,b in combinations(uses,2))
    return top,F

def verify_model(profile,H,model):
    p,q,l,h = profile
    pos = set(model)
    D = {(u,v) for u,v in E if var(u,v) in pos}
    adj = {u:sorted(v for a,v in D if a==u) for u in V}
    deg = [(sum(b==u for a,b in D),len(adj[u])) for u in V]  # (in,out)
    assert [u for u in V if deg[u][1]==3]==list(range(p))
    assert [u for u in V if deg[u][0]==3]==list(range(p,10))
    assert all(min(d)>=3 and d!=(3,3) for d in deg)
    assert {(a,b) for a,b in D if deg[a][1]>3 and deg[b][0]>3}==set(H)
    assert sum(a<p<=b for a,b in D)==l and len(H)==h
    def reach(arcs,u,S):
        A,stack = {u},[u]
        while stack:
            x = stack.pop()
            for a,b in arcs:
                if a==x and b not in S and b not in A:
                    A.add(b)
                    stack.append(b)
        return A
    checks = Counter()
    for n in range(3):
        for S in combinations(V,n):
            rem = set(V)-set(S)
            assert all(reach(D,u,S)==rem for u in rem)
            checks[n]+=1
    assert tuple(checks.values())==(1,10,45)
    witnesses = {}
    for e in H:
        u,v = e
        for S in combinations(sorted(set(V)-{u,v}),2):
            A = reach(D-{e},u,S)
            if v in A: continue
            B = set(V)-A-set(S)
            assert {(a,b) for a,b in D if a in A and b in B}=={e}
            witnesses[str(e)] = [list(S),sorted(A),sorted(B)]
            break
        assert str(e) in witnesses
    data = dict(profile=profile,adjacency=adj,degree_in_out=deg,passed=dict(checks),
                heavy_witnesses_S_A_B=witnesses)
    (ROOT/"candidate.json").write_text(json.dumps(data))
    print("VERIFIED SAT",json.dumps(data),flush=True)

def checked_rup(F,raw):
    # Check every retained addition by unit propagation using a separate
    # solver. Discard deletions, including from the saved RUP certificate.
    kept = []
    with Solver(name="m22") as check:
        if check.append_formula(F,no_return=False) is False: return ["0"]
        for s in list(raw)+["0"]:
            s = s.strip()
            if not s or s.startswith("d"): continue
            ints = list(map(int,s.split()))
            assert ints[-1]==0
            c = ints[:-1]
            if check.propagate(assumptions=[-i for i in c])[0]:
                raise ValueError("non-RUP addition at line "+str(len(kept)+1))
            kept.append(s)
            if not c: return kept
            if check.add_clause(c,no_return=False) is False: return kept+["0"]
    raise AssertionError("no contradiction")

def savegz(path,text):
    with gzip.open(path,"wt",encoding="ascii",compresslevel=1) as f: f.write(text)

def main():
    end = time.monotonic()+float(os.environ.get("CUT310_TOTAL","245"))
    slice_s = float(os.environ.get("CUT310_SLICE","1.5"))
    jobs = []
    print("artifacts",ROOT,flush=True)
    for pr in PROFILES:
        reps = forests(pr[0],pr[1],pr[3])
        jobs.append([(pr,i,H,w) for i,(H,w) in enumerate(reps)])
        print(pr,"heavy forest orbits",len(reps),"labeled",sum(w for H,w in reps),flush=True)
    alljobs = [x for row in zip_longest(*jobs) for x in row if x is not None]
    status = Counter()
    for pr,i,H,weight in alljobs:
        key = "-".join(map(str,pr+(i,)))
        ok = ROOT/(key+".ok")
        if ok.exists(): continue
        if time.monotonic()>=end: break
        nv,F = formula(pr,H)
        with Solver(name="g4",with_proof=True) as s:
            s.append_formula(F)
            timer = Timer(min(slice_s,max(.05,end-time.monotonic())),s.interrupt)
            timer.daemon = True
            timer.start()
            try: result = s.solve_limited(expect_interrupt=True)
            finally: timer.cancel(); timer.join()
            if result is None:
                status["timeout"]+=1
                continue
            if result:
                verify_model(pr,H,s.get_model())
                return
            raw = s.get_proof() or []
        dimacs = f"p cnf {nv} {len(F)}\n"+''.join(
            ' '.join(map(str,c))+(' ' if c else '')+'0\n' for c in F)
        savegz(ROOT/(key+".cnf.gz"),dimacs)
        try:
            proof = '\n'.join(checked_rup(F,raw))+'\n'
        except ValueError as err:
            savegz(ROOT/(key+".drat.gz"),'\n'.join(raw+["0"])+'\n')
            print("unchecked DRAT",key,str(err),flush=True)
            status["unchecked"]+=1
            continue
        savegz(ROOT/(key+".rup.gz"),proof)
        ok.write_text(json.dumps(dict(profile=pr,heavy=H,labeled_weight=weight,
            cnf_sha256=hashlib.sha256(dimacs.encode()).hexdigest(),
            rup_sha256=hashlib.sha256(proof.encode()).hexdigest())))
        status["verified"]+=1
    print("this pass",dict(status))
    for js in jobs:
        pr = js[0][0]
        done,weight,pending = 0,0,[]
        for _,i,H,w in js:
            if (ROOT/("-".join(map(str,pr+(i,)))+".ok")).exists():
                done+=1
                weight+=w
            else: pending.append(i)
        print(pr,"RUP-verified",done,"/",len(js),"labeled covered",weight,
              "pending",pending,flush=True)

if __name__=="__main__": main()
''', encoding="utf-8")
runpy.run_path(str(driver), run_name="__main__")
```
