```python
from itertools import permutations, product
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic

# Decide whether a balanced, two-layer order can avoid EVERY full
# clique plus one outsider, for arbitrary positive integer run lengths.
# Only h[0],...,h[4],t are unknown: second-layer widths are t-h[i].
libs = {x: find_library(x) for x in ("z3", "isl")}
print("exact integer solvers:", libs, flush=True)
mode = "z3" if libs["z3"] else "isl" if libs["isl"] else None
if mode is None:
    print("No native Presburger solver available.")
else:
    lib = C.CDLL(libs[mode])
    ptr, text, integer = C.c_void_p, C.c_char_p, C.c_int
    def bind(name, result, *args):
        f = getattr(lib, name)
        f.restype, f.argtypes = result, list(args)
        return f

    if mode == "z3":
        mkcfg = bind("Z3_mk_config", ptr)
        mkctx = bind("Z3_mk_context", ptr, ptr)
        delctx = bind("Z3_del_context", None, ptr)
        delcfg = bind("Z3_del_config", None, ptr)
        evaluate = bind("Z3_eval_smtlib2_string", text, ptr, text)
        cfg = mkcfg()
    else:
        ctx = bind("isl_ctx_alloc", ptr)()
        parse = bind("isl_set_read_from_str", ptr, ptr, text)
        intersect = bind("isl_set_intersect", ptr, ptr, ptr)
        isempty = bind("isl_set_is_empty", integer, ptr)
        sample = bind("isl_set_sample_point", ptr, ptr)
        pointstr = bind("isl_point_to_str", ptr, ptr)
        freepoint = bind("isl_point_free", ptr, ptr)
        freeset = bind("isl_set_free", ptr, ptr)
        freectx = bind("isl_ctx_free", None, ptr)
        free = C.CDLL(None).free
        free.argtypes, free.restype = [ptr], None

    def cmp(op, a, b):
        return f"({op} {a} {b})" if mode == "z3" else f"({a} {op} {b})"
    def op(name, a, b):
        return f"({name} {a} {b})" if mode == "z3" else f"({a} {name} {b})"
    def join(name, xs):
        xs = list(xs)
        if len(xs) == 1:
            return xs[0]
        if mode == "z3":
            return "(" + name + " " + " ".join(xs) + ")"
        return "(" + (" "+name+" ").join(xs) + ")"

    def decide(names, constraints, model=False):
        if mode == "z3":
            inp = "(set-logic QF_LIA)\n"
            inp += "".join(f"(declare-const {n} Int)\n" for n in names)
            inp += "".join(f"(assert {s})\n" for s in constraints)
            inp += "(check-sat)\n"
            if model:
                inp += "(get-value ("+" ".join(names)+"))\n"
            c = mkctx(cfg)
            out = evaluate(c, inp.encode()).decode().strip()
            delctx(c)
            if out == "unsat":
                return None
            assert out.splitlines()[0] == "sat", out
            return out
        start = "{ [" + ",".join(names) + "] : "
        S = None
        for cond in constraints:
            T = parse(ctx, (start + cond + " }").encode())
            assert T
            S = T if S is None else intersect(S, T)
            assert S
            e = isempty(S)
            assert e in (0,1)
            if e:
                freeset(S)
                return None
        pt = sample(S)
        p = pointstr(pt)
        ans = C.string_at(p).decode()
        free(p)
        freepoint(pt)
        return ans

    def blue(a,b):
        return (a-b)%5 in (0,1,4)
    perms = list(permutations(range(5)))
    def canon(p):
        return min(tuple(s*(x-p[0])%5 for x in p) for s in (-1,1))
    first = sorted(set(map(canon,perms)))

    def instance(layers):
        d = len(layers)
        names = ["t"]+[f"h{j}_{i}" for j in range(d-1) for i in range(5)]
        rem = ["t"]*5
        caps = []
        for j,L in enumerate(layers):
            for x in L:
                h = f"h{j}_{x}" if j<d-1 else rem[x]
                caps.append(h)
                if j<d-1:
                    rem[x] = op("-",rem[x],h)
        constraints = [cmp(">=",h,"1") for h in caps]
        W = sum(layers, ())
        end = op("+","t","t")
        tests = []
        for i in range(5):
            e = (i,(i+1)%5)
            proj = [r for r,x in enumerate(W) if x in e]
            F = [W[r] for r in proj]
            D = ["0"]
            for r in proj:
                D.append(caps[r] if D[-1]=="0" else op("+",D[-1],caps[r]))
            D[-1] = end
            seen = set()
            for r,x in enumerate(W):
                if x in e or not any(blue(x,y) for y in e):
                    continue
                k = sum(j<r for j in proj)
                if (k,x) in seen:
                    continue
                seen.add((k,x))
                # At the lowest rank only the highest clique vertex matters.
                if k==0:
                    if blue(x,F[-1]):
                        return names, None
                    continue
                # At the highest rank the first two clique vertices matter.
                if k==len(F):
                    if not blue(x,F[0]):
                        continue
                    if blue(x,F[1]):
                        return names, None
                    tests.append((0,cmp("=",caps[proj[0]],"1")))
                    continue

                s = D[k]
                q = op("-",end,s)
                # The required zero-based clique indices are {q-1,q}
                # below the median, {q} at it, and {q,q+1} above it.
                # Failure requires intersection with an incompatible run
                # [lo,hi). Merge contiguous such runs in the projection.
                disj = []
                j = 0
                while j<len(F):
                    if blue(x,F[j]):
                        j+=1
                        continue
                    a = j
                    while j<len(F) and not blue(x,F[j]):
                        j+=1
                    lo,hi = D[a],D[j]
                    left = join("or",[cmp("<=",lo,q),
                                      join("and",[cmp("> ",s,"t"),cmp("<=",lo,op("+",q,"1"))])])
                    right = join("or",[cmp("<",q,hi),
                                       join("and",[cmp("<",s,"t"),cmp("<=",q,hi)])])
                    disj.append(join("and",[left,right]))
                tests.append((len(disj),join("or",disj)))
        constraints += [expr for _,expr in sorted(tests,key=lambda p:(p[0],len(p[1])))]
        return names,constraints

    hist = Counter()
    examples = []
    start = monotonic()
    for A,B in product(first,perms):
        names,conds = instance((A,B))
        if conds is None:
            hist["immediate endpoint insertion"]+=1
        elif decide(names,conds) is None:
            hist["no integral assignment avoiding all insertions"]+=1
        else:
            hist["feasible"]+=1
            if len(examples)<5:
                examples.append((A,B,decide(names,conds,model=True)))
    print("ALL two-layer orders; arbitrary positive splits, all integer t:",
          dict(hist),"survivors:",examples,"seconds",round(monotonic()-start,2),flush=True)
    if mode=="z3":
        delcfg(cfg)
    else:
        freectx(ctx)
```
