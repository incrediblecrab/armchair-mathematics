```python
import ctypes as C
import ctypes.util
import itertools
import math
import random
import re
import time
from fractions import Fraction
import numpy as np

# Accelerate the same map cuts by testing them on entire rational cones.
# It suffices to search columns with a common weak sign. In a column with a
# positive entry, replace negative entries by zero. From any fair map for the
# modified instance, move each such column held by an originally negative
# recipient to a positive recipient. In the modified instance the donor loses
# zero and the receiver gains v while losing at most v of repair. Restoring
# the negative entries then only lowers prefix totals (all are outside).
# Prefix 1 is universally fair, so the first two columns may also be swapped.

m = 8
N = 1 << m
full = N-1
all_masks = (1 << N)-1
start = time.monotonic()
survey_end = start+202
end = start+273

def transpose_bits(rows, width):
    k = (width+7)//8
    raw = b"".join(x.to_bytes(k, "little") for x in rows)
    a = np.frombuffer(raw, np.uint8).reshape(len(rows), k)
    cols = np.unpackbits(a, axis=1, bitorder="little")[:, :width].T
    return [int.from_bytes(b.tobytes(), "little")
            for b in np.packbits(cols, axis=1, bitorder="little")]

own = np.array([[(b >> j) & 1 for b in range(N)] for j in range(m)], np.int16)
disjoint = [sum(1 << y for y in range(N) if not y & z) for z in range(N)]

def cone_screen(neg, seconds):
    deadline = min(survey_end, time.monotonic()+seconds)
    sign = [1-2*((neg >> j) & 1) for j in range(m)]
    # On a cone ordering absolute values, the corrected deficit D-3R at
    # every prefix is linear. Its extreme rays are indicator vectors of top-k
    # sets. On such a ray failure is equivalent to D>3: if R=0, D<=0.
    d = np.zeros((N, N), np.int16)
    bad = np.zeros((N, N), bool)
    for j in range(m):
        d += sign[j]*own[j, :, None]*(1-3*own[j, None, :])
        bad |= d > 3
    ray = [int.from_bytes(x.tobytes(), "little")
           for x in np.packbits(bad, axis=1, bitorder="little")]
    families = {}
    def descend(S, failed, order):
        if S == full:
            families.setdefault(failed, order)
            return
        rem = full ^ S
        while rem:
            bit = rem & -rem
            rem ^= bit
            T = S | bit
            descend(T, failed | ray[T], order + (bit.bit_length()-1,))
    descend(0, 0, ())
    # A cone's family contains every ownership mask that COULD fail for
    # some point of the cone. Covering maximal families covers every cone.
    fs = sorted(families, key=int.bit_count, reverse=True)
    incidence = transpose_bits(fs, N)
    coords = sorted(range(N), key=lambda x: -incidence[x].bit_count())
    live = (1 << len(fs))-1
    maximal = []
    for h, f in enumerate(fs):
        unit = 1 << h
        if not live & unit:
            continue
        maximal.append(f)
        sub = live
        for x in coords:
            if not (f >> x) & 1:
                sub &= ~incidence[x]
                if sub == unit:
                    break
        assert sub & unit
        live ^= sub
    assert not live
    P = [all_masks ^ f for f in maximal]
    types = len(P)
    passes = transpose_bits(P, N)
    zs = sorted(range(N), key=lambda z: -passes[z].bit_count())
    universe = (1 << types)-1
    learned = set()
    pairs = 0
    for i, p in enumerate(P):
        reflected = int(format(p, f"0{N}b")[::-1], 2)
        # For a fixed third mask z, these are precisely the second masks y
        # whose complementary first mask passes throughout cone i.
        options = [(z, (reflected >> z) & disjoint[z], passes[z]) for z in zs]
        options = [(z, opts, cover) for z, opts, cover in options if opts and cover]
        for j in range(i, types):
            if (pairs & 127) == 0 and time.monotonic() >= deadline:
                return "budget", (len(fs), types, pairs, len(learned)), None
            pairs += 1
            rest = universe ^ ((1 << j)-1)
            q = P[j]
            for z, opts, cover in options:
                if rest & cover and (ys := opts & q):
                    y = (ys & -ys).bit_length()-1
                    x = full ^ y ^ z
                    learned.add((x,y,z))
                    # The exact disjunctive failure cut for (x,y,z) is
                    # infeasible throughout i x j x each removed cone.
                    rest &= ~cover
                    if not rest:
                        break
            if rest:
                k = (rest & -rest).bit_length()-1
                orders = [families[maximal[h]] for h in (i,j,k)]
                return "needs-LRA", (len(fs), types, pairs, len(learned)), orders
    return "excluded", (len(fs), types, pairs, len(learned)), None

def exact_counts(U):
    out = []
    for t in range(m+1):
        count = 0
        for a in itertools.product(range(3), repeat=t):
            good = True
            for i, row in enumerate(U):
                total = bundle = repair = 0
                for j, r in enumerate(a):
                    v = row[j]
                    total += v
                    if r == i:
                        bundle += v
                        repair = max(repair, -v)
                    else:
                        repair = max(repair, v)
                    if 3*(bundle+repair) < total:
                        good = False
                        break
                if not good:
                    break
            count += good
        out.append(count)
    return out

# If the cone screen cannot reject a triple, run the exact rational cut
# solver there. Failure of the cone screen alone is NOT a counterexample.
def solve_cone(neg, orders, deadline):
    lib = C.CDLL(ctypes.util.find_library("z3"))
    def bind(name, res, *args):
        f = getattr(lib, name)
        f.restype, f.argtypes = res, list(args)
        return f
    ptr, char = C.c_void_p, C.c_char_p
    cfg = bind("Z3_mk_config", ptr)()
    ctx = bind("Z3_mk_context", ptr, ptr)(cfg)
    bind("Z3_del_config", None, ptr)(cfg)
    ev = bind("Z3_eval_smtlib2_string", char, ptr, char)
    destroy = bind("Z3_del_context", None, ptr)
    def send(s):
        out = ev(ctx, s.encode()).decode().strip()
        if "(error" in out:
            raise RuntimeError(out)
        return out
    names = [f"h{i}_{k}" for i in range(3) for k in range(m)]
    sign = [1-2*((neg >> j)&1) for j in range(m)]
    coeff = {}
    definitions = []
    for i, order in enumerate(orders):
        for b in range(N):
            alts = []
            for t in range(1, m+1):
                d = 0
                repair = False
                cs = []
                for j in order:
                    if j < t:
                        owned = (b >> j)&1
                        d += sign[j]*(1-3*owned)
                        repair |= (sign[j] < 0) == bool(owned)
                    cs.append(d-3*int(repair))
                if max(cs) > 0 and tuple(cs) not in alts:
                    alts.append(tuple(cs))
            coeff[i,b] = alts
            lin = []
            for cs in alts:
                terms = []
                for k, c in enumerate(cs):
                    if c:
                        lit = str(c) if c > 0 else f"(- {-c})"
                        terms.append(f"(* {lit} {names[i*m+k]})")
                expr = terms[0] if len(terms) == 1 else "(+ "+" ".join(terms)+")"
                lin.append("(>= "+expr+" 1)")
            expr = "(or "+" ".join(lin)+")" if lin else "false"
            definitions.append(f"(define-fun F{i}_{b} () Bool {expr})")
    rng = random.Random(901+neg)
    h = [[1]*m for _ in range(3)]
    learned = set()
    best = None
    iterations = 0
    try:
        send("(set-logic QF_LRA)\n"+"\n".join(
            f"(declare-const {v} Real)\n(assert (>= {v} 0))" for v in names)
             +"\n"+"\n".join(definitions))
        while True:
            U = [[0]*m for _ in range(3)]
            for i, order in enumerate(orders):
                for k, j in enumerate(order):
                    U[i][j] = sign[j]*sum(h[i][k:])
            P = []
            for row in U:
                states = [(0,0,0)]
                for j,v in enumerate(row):
                    nxt = []
                    for b,d,r in states:
                        for o in (0,1):
                            nd = d+(1-3*o)*v
                            nr = max(r, -v if o else v)
                            if nd <= 3*nr:
                                nxt.append((b | (o<<j), nd, nr))
                    states = nxt
                P.append({b for b,_,_ in states})
            maps = []
            for x in P[0]:
                rem = full ^ x
                y = rem
                while True:
                    if y in P[1] and rem^y in P[2]:
                        maps.append((x,y,rem^y))
                    if not y:
                        break
                    y = (y-1)&rem
            assert not learned.intersection(maps)
            if best is None or len(maps) < best[0]:
                best = (len(maps), U)
            if not maps:
                counts = exact_counts(U)
                assert counts[-1] == 0
                print("COUNTEREXAMPLE:", U, "prefix counts:", counts, flush=True)
                return "counterexample", iterations, len(learned), best
            if time.monotonic() >= deadline:
                return "budget", iterations, len(learned), best
            # Prefer cuts impossible in two rows, or with few possible
            # failure prefixes. Choose only maps that actually survive U.
            rng.shuffle(maps)
            chosen = sorted(maps, key=lambda a: (
                sum(bool(coeff[i,b]) for i,b in enumerate(a)),
                sum(len(coeff[i,b]) for i,b in enumerate(a))))[:16]
            send("\n".join("(assert (or "+" ".join(f"F{i}_{b}" for i,b in enumerate(a))
                           +"))" for a in chosen))
            learned.update(chosen)
            ms = max(1, int(1000*(deadline-time.monotonic())))
            status = send(f"(set-option :timeout {ms})\n(check-sat)")
            iterations += 1
            if status != "sat":
                return status, iterations, len(learned), best
            text = send("(get-value ("+" ".join(names)+"))")
            toks = iter(re.findall(r"\(|\)|[^\s()]+", text))
            def read(tok):
                if tok != "(":
                    return tok
                out = []
                while (v := next(toks)) != ")":
                    out.append(read(v))
                return out
            def rat(x):
                if isinstance(x,str):
                    return Fraction(x)
                if x[0] == "-":
                    return -rat(x[1])
                assert x[0] == "/"
                return rat(x[1])/rat(x[2])
            vals = {v: rat(x) for v,x in read(next(toks))}
            for i in range(3):
                rr = [vals[names[i*m+k]] for k in range(m)]
                den = math.lcm(*(x.denominator for x in rr))
                h[i] = [int(den*x) for x in rr]
    finally:
        destroy(ctx)

classes = [g for g in range(1,full) if (g & 3) != 2]
random.Random(23782).shuffle(classes)
excluded, incomplete, hard = [], [], []
max_types = total_pairs = total_cuts = 0
for g in classes:
    if time.monotonic() >= survey_end:
        break
    status, (nf,nt,npairs,ncuts), orders = cone_screen(g, 4.)
    max_types = max(max_types,nt)
    total_pairs += npairs
    total_cuts += ncuts
    if status == "excluded":
        excluded.append(g)
    elif orders is not None:
        hard.append((g,orders))
    else:
        incomplete.append(g)
    if len(excluded)+len(incomplete)+len(hard) <= 6:
        print("sign mask", g, status, "families/maximal/pairs/distinct cuts",
              (nf,nt,npairs,ncuts), flush=True)
print("EXCLUDED sign masks (bit zero = first item; one = chore):", sorted(excluded),
      "\nbudget:", sorted(incomplete), "\nneed exact cone solve:", [g for g,_ in hard],
      "\nunvisited:", sorted(set(classes)-set(excluded)-set(incomplete)-{g for g,_ in hard}),
      "\nmax types, total pairs, sum of per-class distinct cuts:",
      max_types,total_pairs,total_cuts, flush=True)
for g, orders in hard:
    if end-time.monotonic() < 3:
        break
    result = solve_cone(g, orders, min(end, time.monotonic()+8))
    print("rational cone", g, orders, result, flush=True)
    if result[0] == "counterexample":
        break
if len(excluded) == len(classes):
    print("All (3,8) excluded including uniform signs by the paper; next size m=9.", flush=True)
```
