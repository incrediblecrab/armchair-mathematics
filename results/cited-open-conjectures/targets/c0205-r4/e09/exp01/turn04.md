```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
import hashlib, json, os, tempfile, zipfile
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose3, Minisat22

# Cover every colored forest, including the ones excluded by m+L>9.
trees = {}
for m in range(1, 13):
    for G in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        color = nx.bipartite.color(G)

        @lru_cache(None)
        def rooted(v, parent):
            children = [rooted(w, v) for w in G[v] if w != parent]
            shapes = sorted(s for s, _ in children)
            return ("(" + "".join(shapes) + ")",
                    prod(z for _, z in children) *
                    prod(factorial(k) for k in Counter(shapes).values()))

        for side in (0, 1):
            rows = sorted(v for v in G if color[v] == side)
            cols = sorted(set(G) - set(rows))
            if max(len(rows), len(cols)) > 7:
                continue
            roots = [(int(v not in rows), *rooted(v, None)) for v in G]
            key = min(r[:2] for r in roots)
            aut = sum(r[2] for r in roots if r[:2] == key)
            if key in trees:
                assert trees[key]["aut"] == aut
                continue
            trees[key] = dict(a=len(rows), b=len(cols), m=m, aut=aut,
                              L=sum(d == 1 for _, d in G.degree()),
                              masks=[sum(1 << j for j,w in enumerate(cols) if w in G[v])
                                     for v in rows])

tree_list = [dict(key=k, **trees[k]) for k in sorted(trees)]
by_size = defaultdict(list)
for i,t in enumerate(tree_list):
    by_size[t["m"]].append(i)

coverage, bounded = [], []
for s in combinations_with_replacement(range(1, 13), 3):
    if sum(s) != 14:
        continue
    for f in product(*(by_size[m] for m in s)):
        if any(s[i] == s[i+1] and f[i] > f[i+1] for i in range(2)):
            continue
        ts = [tree_list[i] for i in f]
        if sum(t["a"] for t in ts) != 7:
            continue
        assert sum(t["b"] for t in ts) == 7
        aut = prod(t["aut"] for t in ts) * prod(factorial(k) for k in Counter(f).values())
        w, rem = divmod(factorial(7)**2, aut)
        assert not rem
        excess = max(t["m"] + t["L"] - 9 for t in ts)
        rec = dict(index=len(coverage), trees=f, sizes=s, weight=w, max_excess=excess)
        coverage.append(rec)
        if excess <= 0:
            H, shift = [], 0
            for t in ts:
                H.extend(x << shift for x in t["masks"])
                shift += t["b"]
            assert len(H) == shift == 7 and sum(x.bit_count() for x in H) == 11
            bounded.append((rec, H))

@lru_cache(None)
def labeled(a,b,c):
    if c == 0:
        return int(a+b == 0)
    if a+b < c:
        return 0
    if not a:
        return int(b == c)
    return labeled(a-1,b,c-1) + sum(
        comb(a-1,i-1)*comb(b,j)*i**(j-1)*j**(i-1)*labeled(a-i,b-j,c-1)
        for i in range(1,a+1) for j in range(1,b+1))

assert sum(r["weight"] for r in coverage) == labeled(7,7,3) == 10930062696
assert (len(coverage),len(bounded),sum(r["weight"] for r,H in bounded)) == (1981,64,285988500)

U, V = list(range(1,15)), list(range(15,29))
def instance(H, e, upper=None):
    T = [sum(1 << i for i in range(7) if H[i] >> j & 1) for j in range(7)]
    i,j = e
    cnf = [[U[i]], [V[j]]]
    cnf.extend([-U[p],-V[q]] for p in range(7) for q in range(7)
               if H[p] >> q & 1 and (p,q) != e)
    cnf.extend([-U[p+7],-V[p+7]] for p in range(4))
    for own,opp,fixed in ((U,V,H),(V,U,T)):
        for p in range(14):
            residual,pool = ((6-fixed[p].bit_count(),opp[7:]) if p < 7
                             else (5-int(p < 11),opp[:7]))
            cnf.extend([-own[p], *(-x for x in ss)]
                       for ss in combinations(pool,8-residual))
    card = CardEnc.atleast(U+V,bound=11,top_id=28,encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    if upper is not None:
        axis,limit = upper
        cnf.extend(CardEnc.atmost(U if axis == "U" else V,bound=limit,
                                  top_id=card.nv,encoding=EncType.seqcounter).clauses)
    return cnf

def solve(cnf, proof=False):
    with Glucose3(bootstrap_with=cnf,with_proof=proof) as s:
        if s.solve():
            model = set(s.get_model())
            assert all(any(l in model for l in c) for c in cnf)
            return True, None
        if not proof:
            return False, None
        steps = []
        for line in s.get_proof():
            if line.startswith("d"):
                continue
            xs = list(map(int,line.split()))
            assert xs and xs[-1] == 0
            steps.append(xs[:-1])
            if not steps[-1]:
                break
        if not steps or steps[-1]:
            steps.append([])
        return False, steps

def lines(cs):
    return "".join(" ".join(map(str,(*c,0)))+"\n" for c in cs).encode()

def packed_json(x):
    return json.dumps(x,sort_keys=True,separators=(",",":")).encode()

fd, path = tempfile.mkstemp(prefix="k4n14-final-",suffix=".zip")
os.close(fd)
proofs, orbit_results, stage_counts, stage_weights = [], [], Counter(), Counter()
with zipfile.ZipFile(path,"w") as z:
    def store(name,data):
        info = zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0))
        info.compress_type = zipfile.ZIP_DEFLATED
        z.writestr(info,data)

    store("coverage.json",packed_json(dict(trees=tree_list,forests=coverage)))
    for r,H in bounded:
        E = [(i,j) for i in range(7) for j in range(7) if H[i] >> j & 1]
        bad = [e for e in E if not solve(instance(H,e))[0]]
        result = dict(coverage_index=r["index"], high_row_masks=H,
                      individual_impossible=bad, proofs=[])
        if bad:
            stage = "single"
            queries = [(bad[0], None)]
        else:
            # Both exceptional forests have a degree-four endpoint. Just TWO
            # incident edges already need disjoint sides of size >=8 in 14.
            stage = "packing"
            queries = []
            for axis,which in ((0,"V"),(1,"U")):
                for v in range(7):
                    incident = [e for e in E if e[axis] == v]
                    if len(incident) != 4:
                        continue
                    pair = incident[:2]
                    if all(not solve(instance(H,e,(which,7)))[0] for e in pair):
                        assert all(solve(instance(H,e,(which,8)))[0] for e in pair)
                        queries = [(e,(which,7)) for e in pair]
                        result.update(common_vertex=v, disjoint_side=which,
                                      certified_minima=[8,8], universe_size=14)
                        break
                if queries:
                    break
            assert len(queries) == 2, H
            print("Two-edge packing obstruction:",H,queries,"8+8 > 14",flush=True)
        for n,(e,upper) in enumerate(queries):
            cnf = instance(H,e,upper)
            sat,steps = solve(cnf,True)
            assert not sat
            tag = f"orbit-{r['index']:04d}/{n}"
            nv = max(abs(x) for c in cnf for x in c)
            store(tag+".cnf",f"p cnf {nv} {len(cnf)}\n".encode()+lines(cnf))
            store(tag+".rup",lines(steps))
            p = dict(tag=tag,edge=e,upper=upper,additions=len(steps))
            proofs.append((H,p))
            result["proofs"].append(p)
        result["stage"] = stage
        stage_counts[stage] += 1
        stage_weights[stage] += r["weight"]
        orbit_results.append(result)

    assert stage_counts == {"single":62,"packing":2}
    assert stage_weights == {"single":285812100,"packing":176400}
    assert len(proofs) == stage_counts["single"] + 2*stage_counts["packing"] == 66
    store("exclusions.json",packed_json(orbit_results))

# Verify the actual stored instances and proofs, not just the generator output.
def read_clauses(raw):
    out = []
    for line in raw.splitlines():
        xs = list(map(int,line.split()))
        assert xs and xs[-1] == 0 and 0 not in xs[:-1]
        out.append(xs[:-1])
    return out

nsteps = 0
with zipfile.ZipFile(path) as z:
    assert z.testzip() is None and len(z.namelist()) == 2+2*len(proofs)
    assert z.read("coverage.json") == packed_json(dict(trees=tree_list,forests=coverage))
    assert z.read("exclusions.json") == packed_json(orbit_results)
    for H,p in proofs:
        header,body = z.read(p["tag"]+".cnf").split(b"\n",1)
        cnf = read_clauses(body)
        assert cnf == instance(H,p["edge"],p["upper"])
        assert header.split() == [b"p",b"cnf",str(max(abs(l) for c in cnf for l in c)).encode(),
                                   str(len(cnf)).encode()]
        steps = read_clauses(z.read(p["tag"]+".rup"))
        assert len(steps) == p["additions"] and steps[-1] == []
        with Minisat22() as checker:
            consistent = True
            for c in cnf:
                if consistent:
                    consistent = checker.add_clause(c,no_return=False)
            for c in steps:
                if consistent:
                    assert not checker.propagate(assumptions=[-l for l in c])[0], (p,c)
                    consistent = checker.add_clause(c,no_return=False)
            assert not consistent
        nsteps += len(steps)

print("Coverage: 1981 colored orbits; 64 satisfy the component bound.")
print("Checked exclusions:",dict(stage_counts),"labeled weights:",dict(stage_weights))
print("Histogram of individually impossible heavy edges per bounded orbit:",
      sorted(Counter(len(r["individual_impossible"]) for r in orbit_results).items()))
print("Stored and replayed:",len(proofs),"UNSAT instances;",nsteps,"RUP additions.")
with open(path,"rb") as f:
    print("Archive:",path,"bytes",os.path.getsize(path),
          "SHA-256",hashlib.file_digest(f,"sha256").hexdigest(),flush=True)
```
