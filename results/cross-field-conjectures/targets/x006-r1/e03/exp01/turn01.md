```python
import tempfile, pathlib, sys

work = pathlib.Path(tempfile.mkdtemp(prefix="tprop9-"))
src = r'''
import ctypes as C, ctypes.util, itertools, math, random, re, time
from fractions import Fraction
from functools import lru_cache
import numpy as np

H = np.array([tuple(sum(1 << j for j,a in enumerate(h) if a == i)
                    for i in range(3)) for h in itertools.product(range(3), repeat=8)],
             dtype=np.int16)
assert H.shape == (6561,3)

def library():
    paths = [ctypes.util.find_library("z3")]
    try:
        import z3
        paths.append(z3.z3core._lib._name)
    except (ImportError, AttributeError):
        pass
    for p in paths + ["libz3.so.4","libz3.so","libz3.dylib"]:
        if p:
            try: return C.CDLL(p)
            except OSError: pass
    return None

lib = library()
if lib:
    P, S = C.c_void_p, C.c_char_p
    for name, result, args in [
        ("Z3_mk_config",P,[]), ("Z3_mk_context",P,[P]), ("Z3_del_config",None,[P]),
        ("Z3_del_context",None,[P]), ("Z3_eval_smtlib2_string",S,[P,S])]:
        f = getattr(lib,name)
        f.restype, f.argtypes = result,args

def sexpr(text):
    root, stack = [], []
    cur = root
    for t in re.findall(r"\(|\)|[^\s()]+",text):
        if t == "(":
            q = []; cur.append(q); stack.append(cur); cur = q
        elif t == ")": cur = stack.pop()
        else: cur.append(t)
    return root

def rational(t):
    if isinstance(t,str): return Fraction(t)
    if t[0] == "/": return rational(t[1])/rational(t[2])
    if t[0] == "-": return -rational(t[1])
    raise ValueError(t)

def ints(row):
    d = math.lcm(*(x.denominator for x in row))
    return [int(x*d) for x in row]

# Numeric oracle, exact even if the SMT model has very large denominators.
def tables(row, c):
    earlier, blocked, vulnerable = [], [], []
    k = 2 if c & 256 else 1
    for mask in range(256):
        d = r = 0
        ok = True
        for j,x in enumerate(row[:8]):
            owned = (mask >> j) & 1
            chore = (c >> j) & 1
            d += (1-3*owned) * (-x if chore else x)
            if owned == chore: r = max(r,x)
            if d > 3*r: ok = False; break
        earlier.append(ok)
        b = row[8]
        blocked.append(ok and d+k*b > 3*max(r,b))
        vulnerable.append(ok and d > (3-k)*r)
    return tuple(np.array(x,dtype=bool) for x in (earlier,blocked,vulnerable))

def histories(rows,c):
    ts = [tables(row,c) for row in rows]
    fair = np.logical_and.reduce([ts[i][0][H[:,i]] for i in range(3)])
    hit = sum(ts[i][1][H[:,i]].astype(int) for i in range(3))
    vuln = sum(ts[i][2][H[:,i]].astype(int) for i in range(3))
    need = 3 if c & 256 else 2
    return fair, fair & (hit < need), fair & (vuln < need)

# Independent verifier: all 512 masks, all prefixes, then exact disjoint unions.
def certificate(rows,c):
    signed = [[-x if c >> j & 1 else x for j,x in enumerate(row)] for row in rows]
    reachable = {0}; sizes = []; passes = []
    for row in signed:
        passing = []
        for mask in range(512):
            own = total = repair = 0
            for j,u in enumerate(row):
                total += u
                if mask >> j & 1:
                    own += u; repair = max(repair,-u)
                else: repair = max(repair,u)
                if 3*(own+repair) < total: break
            else: passing.append(mask)
        reachable = {p|q for p in reachable for q in passing if not p&q}
        sizes.append(len(reachable)); passes.append(len(passing))
    return signed,passes,sizes,511 in reachable

def smt_op(op, terms, empty):
    terms = list(terms)
    if not terms: return empty
    if len(terms) == 1: return terms[0]
    return "(" + op + " " + " ".join(terms) + ")"

def run(c, seconds=17, batch=28):
    if not lib: return "NO_NATIVE_Z3"
    rng = random.Random(9019+c)
    cfg = lib.Z3_mk_config(); ctx = lib.Z3_mk_context(cfg); lib.Z3_del_config(cfg)
    def ev(s):
        v = lib.Z3_eval_smtlib2_string(ctx,s.encode()).decode().strip()
        if "(error " in v: raise RuntimeError(v[:1000])
        return v
    x = [[f"x{i}_{j}" for j in range(9)] for i in range(3)]
    names = sum(x,[])
    todo = []; emitted = set()
    def define(name,typ,body):
        if name not in emitted:
            emitted.add(name); todo.append(f"(define-fun {name} () {typ} {body})")
        return name
    def loss(i,t,m,last=False):
        name = f"{'b' if last else 'f'}{i}_{t}_{m}"
        if name in emitted: return name
        coeff = [(1-3*((m>>j)&1))*(-1 if c>>j&1 else 1) for j in range(t)]
        eligible = [j for j,z in enumerate(coeff) if z>0]
        k = 2 if c&256 else 1
        if sum(coeff[j] for j in eligible) + (k if last else 0) <= 3:
            return "false"
        parts = [w if z==1 else f"(* {z} {w})" if z>0 else
                 f"(- {w})" if z==-1 else f"(- (* 2 {w}))"
                 for z,w in zip(coeff,x[i])]
        d = define(f"d{i}_{t}_{m}","Real",smt_op("+",parts,"0"))
        v = d if not last else f"(+ {d} (* {k} {x[i][8]}))"
        # Include the zero repair, every eligible old repair, and (at nine) the new one.
        tests = [f"(> {v} 0)"] + [f"(> {v} (* 3 {x[i][j]}))" for j in eligible]
        if last: tests.append(f"(> {d} (* {3-k} {x[i][8]}))")
        return define(name,"Bool",smt_op("and",tests,"true"))
    @lru_cache(None)
    def early(i,m):
        ts = []
        for t in range(1,9):
            if ((m^c)>>(t-1))&1: continue  # favorable arrival cannot introduce failure
            f = loss(i,t,m&((1<<t)-1))
            if f!="false": ts.append(f)
        return define(f"e{i}_{m}","Bool",smt_op("or",ts,"false"))
    def cut(h):
        e = [early(i,m) for i,m in enumerate(h)]
        b = [loss(i,8,m,True) for i,m in enumerate(h)]
        if c&256: e.append(smt_op("and",b,"true"))
        else: e.extend(smt_op("and",[b[i],b[j]],"true") for i,j in [(0,1),(0,2),(1,2)])
        todo.append("(assert "+smt_op("or",e,"false")+")")
    try:
        init = ["(set-logic QF_LRA)","(set-option :produce-models true)"]
        for w in names:
            init += [f"(declare-const {w} Real)", f"(assert (>= {w} 0))"]
        for row in x: init.append("(assert (= (+ "+" ".join(row)+") 1))")
        init.append("(assert (<= x0_0 x1_0 x2_0))")
        ev("\n".join(init))
        scores = []
        for m in range(256):
            w = s = 0
            for j in range(8):
                if not ((c^m)>>j&1):
                    w += 2 if c>>j&1 else 1
                    s += int(w>3)
            scores.append(s)
        scores = np.array(scores)[H].sum(axis=1)
        deadline = time.monotonic()+seconds
        rounds = cuts = 0; worst = 6562; seen = set(); last = None
        while time.monotonic()<deadline:
            ms = max(1,int(1000*(deadline-time.monotonic())))
            ev(f"(set-option :timeout {ms})")
            st = ev("(check-sat)")
            if st != "sat": return st,rounds,cuts,worst,last
            vals = dict(sexpr(ev("(get-value ("+" ".join(names)+"))"))[0])
            rows = [ints([rational(vals[w]) for w in row]) for row in x]
            fair,ext,robust = histories(rows,c)
            ids = np.flatnonzero(ext).tolist()
            last = (int(fair.sum()),len(ids),int(robust.sum()))
            worst = min(worst,len(ids)); rounds+=1
            if not ids:
                cert = certificate(rows,c)
                assert not cert[-1],cert
                return "COUNTEREXAMPLE",cert
            rng.shuffle(ids)
            best = sorted(ids,key=lambda p:scores[p])[:batch//2]
            targets = list(dict.fromkeys(best+ids[:batch]))
            added = 0
            for p in targets:
                h = tuple(map(int,H[p]))
                assert h not in seen
                if added>=batch: break
                cut(h); seen.add(h); added+=1
            cuts += added
            ev("\n".join(todo)); todo.clear()
        return "budget",rounds,cuts,worst,last
    finally:
        early.cache_clear()
        lib.Z3_del_context(ctx)

def pilot(c,number=24):
    rng = random.Random(4017+c)
    counts=[]
    for a in range(number):
        rows = [[rng.randrange(0,12) for _ in range(9)] for i in range(3)]
        fair,ext,robust = histories(rows,c)
        counts.append((int(fair.sum()),int(ext.sum()),int(robust.sum())))
        if not ext.any():
            cert=certificate(rows,c)
            assert not cert[-1]
            print("COUNTEREXAMPLE",c,cert,flush=True)
    return tuple(min(col) for col in zip(*counts))
'''
module = work / "experiment.py"
module.write_text(src)
sys.path.insert(0,str(work))
import experiment as e
print("module",module,"native solver",bool(e.lib),flush=True)
print("pilot: minima over 24 integer models: fair at eight, extendable, safe for every ninth magnitude",flush=True)
for prefix in (191,247,251):
    for c in (prefix,prefix+256):
        print("mask",c,"pilot",e.pilot(c),"incremental",e.run(c),flush=True)
```
