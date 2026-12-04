```python
import ctypes as C
import ctypes.util
import importlib.util
import itertools
import math
import random
import re
import shutil
import time
from fractions import Fraction

print("solver availability:",
      {p: bool(importlib.util.find_spec(p)) for p in ("z3", "cvc5", "pysat")},
      "libz3:", ctypes.util.find_library("z3"),
      "executables:", {p: shutil.which(p) for p in ("z3", "cvc5")}, flush=True)

def survivor_data(U):
    m = len(U[0])
    passing = []
    for row in U:
        states = [(0, 0, 0)]  # mask, D, best repair
        for j, v in enumerate(row):
            nxt = []
            for mask, d, r in states:
                for owned in (0, 1):
                    nd = d + (1 - 3*owned)*v
                    nr = max(r, -v if owned else v)
                    if nd <= 3*nr:
                        nxt.append((mask | (owned << j), nd, nr))
            states = nxt
        passing.append({mask for mask, _, _ in states})
    full = (1 << m) - 1
    maps = []
    for x in sorted(passing[0]):
        available = full ^ x
        y = available
        while True:
            if y in passing[1] and (available ^ y) in passing[2]:
                maps.append((x, y, available ^ y))
            if y == 0:
                break
            y = (y-1) & available
    return tuple(map(len, passing)), maps

def exhaustive_counts(U):
    m = len(U[0])
    counts = [1]
    for t in range(1, m+1):
        passing = 0
        for a in itertools.product(range(3), repeat=t):
            good = True
            for i, row in enumerate(U):
                total = own = repair = 0
                for j, recipient in enumerate(a):
                    v = row[j]
                    total += v
                    if recipient == i:
                        own += v
                        repair = max(repair, -v)
                    else:
                        repair = max(repair, v)
                    if 3*(own+repair) < total:
                        good = False
                        break
                if not good:
                    break
            passing += good
        counts.append(passing)
    return counts

def backend():
    if importlib.util.find_spec("z3"):
        import z3
        solver = z3.SolverFor("QF_LRA")
        decl = {}
        def setup(names):
            decl.update((v, z3.Real(v)) for v in names)
        def add(text):
            solver.add(z3.parse_smt2_string("(assert "+text+")", decls=decl))
        def check(names, ms):
            solver.set(timeout=ms)
            status = solver.check()
            if status != z3.sat:
                return str(status), None
            model = solver.model()
            vals = [model.eval(decl[v], model_completion=True) for v in names]
            return "sat", [Fraction(v.numerator_as_long(), v.denominator_as_long()) for v in vals]
        return setup, add, check
    lib = ctypes.util.find_library("z3")
    if not lib:
        return None
    z = C.CDLL(lib)
    def sig(name, result, *args):
        f = getattr(z, name)
        f.restype, f.argtypes = result, list(args)
        return f
    ptr, char = C.c_void_p, C.c_char_p
    cfg = sig("Z3_mk_config", ptr)()
    ctx = sig("Z3_mk_context", ptr, ptr)(cfg)
    ev = sig("Z3_eval_smtlib2_string", char, ptr, char)
    def send(s):
        out = ev(ctx, s.encode()).decode().strip()
        if "(error" in out:
            raise RuntimeError(out)
        return out
    def setup(names):
        send("(set-logic QF_LRA)\n"+"\n".join("(declare-const "+v+" Real)" for v in names))
    def add(text):
        send("(assert "+text+")")
    def check(names, ms):
        status = send(f"(set-option :timeout {ms})\n(check-sat)")
        if status != "sat":
            return status, None
        tokens = iter(re.findall(r"\(|\)|[^\s()]+", send("(get-value ("+" ".join(names)+"))")))
        def read(tok):
            if tok != "(":
                return tok
            out = []
            while (tok := next(tokens)) != ")":
                out.append(read(tok))
            return out
        def number(x):
            if isinstance(x, str):
                return Fraction(x)
            if x[0] == "-" and len(x) == 2:
                return -number(x[1])
            if x[0] == "/" and len(x) == 3:
                return number(x[1])/number(x[2])
            raise ValueError(x)
        vals = dict(read(next(tokens)))
        return status, [number(vals[v]) for v in names]
    return setup, add, check

def experiment(m, seconds, seed):
    engine = backend()
    if engine is None:
        print("No libz3/z3py; an exact SAT + rational linear feasibility backend is needed.")
        return "missing"
    setup, add, check = engine
    names = [f"u{i}_{j}" for i in range(3) for j in range(m)]
    setup(names)
    add("(<= u0_0 u1_0 u2_0)")  # relabel rows; imposes no magnitude restriction
    cache = {}
    def row_failure(i, mask):
        key = (i, mask)
        if key in cache:
            return cache[key]
        terms, corrections, alternatives = [], [], []
        for j in range(m):
            v = names[i*m+j]
            owned = (mask >> j) & 1
            terms.append(f"(* (- 2) {v})" if owned else v)
            corrections.append(f"(* (- 3) {v})" if owned else f"(* 3 {v})")
            t = j+1
            if t + (mask % (1 << t)).bit_count() <= 3:
                continue  # D <= (t + number owned)*R
            d = "(+ "+" ".join(terms)+")"
            alternatives.append("(let ((d "+d+")) (and (>= d 1) "+
                                " ".join("(>= (- d "+q+") 1)" for q in corrections)+"))")
        cache[key] = "(or "+" ".join(alternatives)+")" if alternatives else "false"
        return cache[key]
    rng = random.Random(seed)
    U = [[0]*m for _ in range(3)]
    learned = set()
    best = None
    start = time.monotonic()
    iteration = 0
    while True:
        sizes, maps = survivor_data(U)
        assert not learned.intersection(maps)
        if best is None or len(maps) < best[0]:
            best = (len(maps), [r[:] for r in U], sizes)
            print("record", m, iteration, "cuts", len(learned), "row masks", sizes,
                  "fair maps", len(maps), "U", U, flush=True)
        if not maps:
            counts = exhaustive_counts(U)
            assert counts[-1] == 0
            print("COUNTEREXAMPLE", U, "prefix counts", counts, flush=True)
            return "counterexample"
        if time.monotonic()-start >= seconds:
            print("time budget; best exact prefix counts", exhaustive_counts(best[1]), flush=True)
            return "unknown"
        # Include a balanced survivor, then diversify the remaining cuts.
        rng.shuffle(maps)
        chosen = [min(maps, key=lambda a: sum(x.bit_count()**2 for x in a))]
        chosen += [a for a in maps if a != chosen[0]][:5]
        for a in chosen:
            add("(or "+" ".join(row_failure(i, x) for i, x in enumerate(a))+")")
            learned.add(a)
        ms = min(45000, max(1, int(1000*(seconds-(time.monotonic()-start)))))
        status, vals = check(names, ms)
        iteration += 1
        print("check", iteration, "cuts", len(learned), status, flush=True)
        if status != "sat":
            print("size", m, "last status", status, "best exact prefix counts",
                  exhaustive_counts(best[1]), flush=True)
            return status
        den = math.lcm(*(x.denominator for x in vals))
        U = [[int(den*x) for x in vals[i*m:(i+1)*m]] for i in range(3)]

m = 8
end = time.monotonic()+210
while time.monotonic() < end:
    status = experiment(m, end-time.monotonic(), 261123782)
    if status != "unsat":
        break
    print("Entire size excluded:", (3,m), flush=True)
    m += 1
```
