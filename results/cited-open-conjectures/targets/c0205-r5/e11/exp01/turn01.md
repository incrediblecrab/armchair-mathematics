```python
from itertools import combinations, product
import ctypes
import ctypes.util
import shutil
import subprocess

R = (50, 81, 137, 517, 14, 323, 294, 780, 664, 240)
I = range(10)
F = (1 << 10) - 1
C = [sum(1 << i for i in I if R[i] >> j & 1) for j in I]
assert all(not (R[i] >> i & 1) for i in I)

def reachable(rows, start, live):
    seen = start
    todo = start
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

# Independent baseline, directly deleting actual vertices and arcs.
small = [F ^ sum(1 << i for i in s)
         for r in range(3) for s in combinations(I, r)]
passed = sum(all(reachable(R, 1 << i, live) == live
                 for i in I if live >> i & 1) for live in small)
disp = []
for i in I:
    for j in I:
        if R[i] >> j & 1:
            h = list(R)
            h[i] ^= 1 << j
            if all(reachable(h, 1 << i, live) >> j & 1
                   for live in small if live >> i & live >> j & 1):
                disp.append((i, j))
print("Unit weights, k=3: deletion sets passing", passed, "/", len(small),
      "arcs", sum(x.bit_count() for x in R), "dispensable", disp, flush=True)

def both(op, args):
    args = list(args)
    if len(args) == 1:
        return args[0]
    return "(" + op + " " + " ".join(args) + ")"

smt = ["(set-logic QF_LIA)", "(declare-const k Int)"]
def require(expr):
    smt.append("(assert " + expr + ")")

for i in I:
    smt.extend([f"(declare-const w{i} Int)", f"(declare-const c{i} Bool)"])
    require(f"(>= w{i} 1)")
    require(f"(=> c{i} (>= w{i} 2))")  # singleton clique = singleton independent set
smt.append("(define-fun a0 () Int 0)")
for m in range(1, F+1):
    b = m & -m
    smt.append(f"(define-fun a{m} () Int (+ a{m^b} w{b.bit_length()-1}))")
require("(>= k 3)")
require(f"(> a{F} k)")
for i in I:
    extra = f"(ite c{i} (- w{i} 1) 0)"
    out = f"(+ a{R[i]} {extra})"
    inc = f"(+ a{C[i]} {extra})"
    require(f"(and (>= {out} k) (>= {inc} k) (or (> {out} k) (> {inc} k)))")

# The ten residual nodes exclude BOTH distinguished endpoints. A zero-size
# residual node can always be deleted at cost zero, so it needs no case split.
union = [0]*(F+1)
for m in range(1, F+1):
    b = m & -m
    union[m] = union[m^b] | R[b.bit_length()-1]

from functools import lru_cache
@lru_cache(None)
def separators(first, last):
    minimal = []
    cuts = bytearray(F+1)
    for m in range(F+1):
        live = F ^ m
        seen = first & live
        while not seen & last:
            nxt = seen | (union[seen] & live)
            if nxt == seen:
                cuts[m] = 1
                break
            seen = nxt
        if cuts[m] and not any(cuts[m ^ (1 << t)] for t in I if m >> t & 1):
            minimal.append(m)
    return tuple(minimal)

counts = [0, 0]
alternatives = [0, 0]
for i, j in product(I, repeat=2):
    ends = sorted({i, j})
    for flags in product((False, True), repeat=len(ends)):
        clique = dict(zip(ends, flags))
        guard = [f"c{t}" if clique[t] else f"(not c{t})" for t in ends]
        if i == j:
            guard.append(f"(>= w{i} 2)")
        first = R[i] | (int(clique[i]) << i)
        last = C[j] | (int(clique[j]) << j)
        edge = int(clique[i] if i == j else (R[i] >> j & 1))
        terms = []
        for m in separators(first, last):
            sub = ((m >> i) & 1) + ((m >> j) & 1)
            cost = f"(- a{m} {sub})" if sub else f"a{m}"
            terms.append(f"({'<' if edge else '>='} {cost} k)")
        assert terms
        counts[edge] += 1
        alternatives[edge] += len(terms)
        require(f"(=> {both('and', guard)} {both('or' if edge else 'and', terms)})")
print("Guarded cases (nonarc, arc):", counts,
      "minimal separators in those cases:", alternatives, flush=True)
text = "\n".join(smt)
names = ["k"] + [f"w{i}" for i in I] + [f"c{i}" for i in I]

try:
    import z3
except ImportError:
    z3 = None

if z3 is not None:
    sol = z3.SolverFor("QF_LIA")
    sol.set(timeout=180000)
    sol.from_string(text)
    result = sol.check()
    print("SMT:", result, flush=True)
    if result == z3.sat:
        model = sol.model()
        print([(n, str(model.eval(z3.Bool(n) if n.startswith("c") else z3.Int(n),
                                  model_completion=True))) for n in names])
    elif result == z3.unknown:
        print(sol.reason_unknown())
else:
    exe = shutil.which("z3")
    libname = ctypes.util.find_library("z3")
    print("Z3 executable / library:", exe, libname, flush=True)
    if exe or libname:
        def run(query):
            data = "(set-option :timeout 100000)\n" + text + "\n" + query
            if exe:
                p = subprocess.run([exe, "-in"], input=data, text=True,
                                   capture_output=True, timeout=110)
                return (p.stdout + p.stderr).strip()
            lib = ctypes.CDLL(libname)
            ptr = ctypes.c_void_p
            for name, args, rest in [
                ("Z3_mk_config", [], ptr), ("Z3_mk_context", [ptr], ptr),
                ("Z3_eval_smtlib2_string", [ptr, ctypes.c_char_p], ctypes.c_char_p),
                ("Z3_del_context", [ptr], None), ("Z3_del_config", [ptr], None)
            ]:
                f = getattr(lib, name)
                f.argtypes, f.restype = args, rest
            cfg = lib.Z3_mk_config()
            ctx = lib.Z3_mk_context(cfg)
            answer = lib.Z3_eval_smtlib2_string(ctx, data.encode()).decode().strip()
            lib.Z3_del_context(ctx)
            lib.Z3_del_config(cfg)
            return answer
        result = run("(check-sat)")
        print("SMT:", result, flush=True)
        if result == "sat":
            print(run("(check-sat)\n(get-value (" + " ".join(names) + "))"))
    else:
        import importlib.util
        print("Available fallback modules:",
              [n for n in ("pysat", "sympy", "cvc5", "pysmt", "ortools")
               if importlib.util.find_spec(n)])
```
