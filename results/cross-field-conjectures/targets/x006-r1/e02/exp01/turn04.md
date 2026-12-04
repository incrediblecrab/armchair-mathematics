```python
import ctypes as C
import ctypes.util
import itertools
import math
import random
import re
import time
from fractions import Fraction
from functools import lru_cache

import numpy as np

# Size (3,8) was excluded. Test (3,9) with the same recipient-map cuts.
# Eliminate some tail variables separately in each row's failure disjunct.
# This is a relaxation for counterexample search: UNSAT is conclusive;
# surviving cone triples must go to the original, unrelaxed rational solver.

m, N, full = 9, 512, 511
ALL = (1 << N) - 1
start = time.monotonic()
survey_end, end = start + 213, start + 273
disjoint = [sum(1 << y for y in range(N) if not y & z) for z in range(N)]

def transpose(rows, width):
    k = (width + 7) // 8
    raw = b"".join(x.to_bytes(k, "little") for x in rows)
    a = np.frombuffer(raw, np.uint8).reshape(len(rows), k)
    cols = np.unpackbits(a, axis=1, bitorder="little")[:, :width].T
    return [int.from_bytes(b.tobytes(), "little")
            for b in np.packbits(cols, axis=1, bitorder="little")]

@lru_cache(maxsize=12)
def prefix_rays(k, neg):
    B = 1 << k
    indices = np.arange(B, dtype=np.int16)
    d = np.zeros((B, B), np.int16)
    bad = np.zeros((B, B), bool)
    for j in range(k):
        o = (indices >> j) & 1
        d += (1-2*((neg >> j) & 1))*o[:, None]*(1-3*o[None, :])
        bad |= d > 3
    return bad, d

def screen(k, neg, deadline):
    B = 1 << k
    bad, d = prefix_rays(k, neg % B)
    # A tail outside good contributes at most q to D, an owned chore
    # at most 2q, where q is the largest tail repair. All other tail
    # terms are nonpositive. L is the sum of those coefficients.
    # Uniform safety over all tail magnitudes is exactly L<=3 and
    # D_prefix <= (3-L)*R_prefix, in addition to earlier prefix tests.
    # Necessity: set favorable entries to zero and adverse ones to
    # R_prefix (or arbitrarily large when L>3). Sufficiency holds at
    # intermediate tail prefixes as well, since their load is <= L.
    masks = np.arange(N, dtype=np.int16)
    load = np.zeros(N, np.int16)
    for j in range(k, m):
        o = (masks >> j) & 1
        load += 2*o if (neg >> j) & 1 else 1-o
    fail = bad[:, masks % B] | (load > 3) | (d[:, masks % B] > 3-load)
    # For L<=3 a zero repair on an indicator ray implies D<=0, so the
    # comparison against 3-L above is exact even on those rays.
    rays = [int.from_bytes(r.tobytes(), "little")
            for r in np.packbits(fail, axis=1, bitorder="little")]
    fam = {}
    def descend(S, f, order):
        if S == B-1:
            fam.setdefault(f, order)
            return
        rem = (B-1) ^ S
        while rem:
            b = rem & -rem
            rem ^= b
            T = S | b
            descend(T, f | rays[T], order + (b.bit_length()-1,))
    descend(0, 0, ())
    fs = sorted(fam, key=int.bit_count, reverse=True)
    incidence = transpose(fs, N)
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
    P = [ALL ^ f for f in maximal]
    nt = len(P)
    passes = transpose(P, N)
    zs = sorted(range(N), key=lambda z: -passes[z].bit_count())
    flips = [int(format(p, f"0{N}b")[::-1], 2) for p in P]
    def result(status, pairs, triple=None):
        return (status, len(fs), nt, pairs,
                None if triple is None else [fam[maximal[h]] for h in triple])
    # Cheap diagonal cuts first; a diagonal hole is not a counterexample.
    for i, p in enumerate(P):
        if not any((p >> z) & 1 and (flips[i] >> z) & disjoint[z] & p for z in zs):
            return result("hole", 0, (i,i,i))
    pairs = 0
    universe = (1 << nt)-1
    for i in range(nt):
        opts = [((flips[i] >> z) & disjoint[z], passes[z]) for z in zs]
        opts = [(o,c) for o,c in opts if o and c]
        for j in range(i, nt):
            if (pairs & 255) == 0 and time.monotonic() >= deadline:
                return result("budget", pairs)
            pairs += 1
            rest = universe ^ ((1 << j)-1)
            q = P[j]
            for o, cover in opts:
                if rest & cover and o & q:
                    rest &= ~cover
                    if not rest:
                        break
            if rest:
                h = (rest & -rest).bit_length()-1
                return result("hole", pairs, (i,j,h))
    return result("excluded", pairs)

def survivors(U):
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
                        nxt.append((b | (o << j), nd, nr))
            states = nxt
        P.append({b for b,_,_ in states})
    maps = []
    for x in P[0]:
        rem = full ^ x
        y = rem
        while True:
            if y in P[1] and (rem ^ y) in P[2]:
                maps.append((x,y,rem ^ y))
            if not y:
                break
            y = (y-1) & rem
    return maps

def exhaustive(U):
    out = []
    for t in range(m+1):
        count = 0
        for a in itertools.product(range(3), repeat=t):
            good = True
            for i,row in enumerate(U):
                total = bundle = repair = 0
                for j,recipient in enumerate(a):
                    v = row[j]
                    total += v
                    if recipient == i:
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

lib = C.CDLL(ctypes.util.find_library("z3"))
def sig(name, result, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, list(args)
    return f
ptr, char = C.c_void_p, C.c_char_p
mkcfg = sig("Z3_mk_config", ptr)
mkctx = sig("Z3_mk_context", ptr, ptr)
delcfg = sig("Z3_del_config", None, ptr)
delctx = sig("Z3_del_context", None, ptr)
ev = sig("Z3_eval_smtlib2_string", char, ptr, char)

def exact_cone(k, neg, orders, deadline):
    cfg = mkcfg()
    ctx = mkctx(cfg)
    delcfg(cfg)
    def send(text):
        out = ev(ctx, text.encode()).decode().strip()
        if "(error" in out:
            raise RuntimeError(out)
        return out
    def read_model(text):
        toks = iter(re.findall(r"\(|\)|[^\s()]+", text))
        def read(tok):
            if tok != "(":
                return tok
            a = []
            while (v := next(toks)) != ")":
                a.append(read(v))
            return a
        def rat(x):
            if isinstance(x,str):
                return Fraction(x)
            if x[0] == "-":
                return -rat(x[1])
            assert x[0] == "/"
            return rat(x[1])/rat(x[2])
        return {v: rat(x) for v,x in read(next(toks))}
    try:
        # x variables are nonnegative magnitudes, not signed utilities.
        vs = [[f"x{i}_{j}" for j in range(m)] for i in range(3)]
        sign = [1-2*((neg >> j)&1) for j in range(m)]
        cs = ["(set-logic QF_LRA)"]
        for i,order in enumerate(orders):
            for v in vs[i]:
                cs += [f"(declare-const {v} Real)", f"(assert (>= {v} 0))"]
            cs.append("(assert (>= "+" ".join(vs[i][j] for j in order)+"))")
        send("\n".join(cs))
        rng = random.Random(261123782+neg+k)
        U = []
        for i,order in enumerate(orders):
            r = [rng.randrange(1,k+3) for _ in range(m)]
            for h,j in enumerate(order):
                r[j] = k-h
            U.append([a*s for a,s in zip(r,sign)])
        cache = {}
        def failure(i,b):
            if (i,b) in cache:
                return cache[i,b]
            order = orders[i]
            terms, adverse, alts = [], [], []
            for j in range(m):
                o = (b >> j)&1
                c = sign[j]*(1-3*o)
                v = vs[i][j]
                terms.append(v if c == 1 else f"(* {c} {v})" if c > 0 else
                             f"(* (- {-c}) {v})")
                if c > 0:
                    adverse.append(j)
                if sum(1+((b >> h)&1) for h in adverse) <= 3:
                    continue
                lead = next((h for h in order if h in adverse), None)
                repairs = ([lead] if lead is not None else []) + [h for h in adverse if h >= k]
                d = "(+ "+" ".join(terms)+")"
                alts.append("(let ((d "+d+")) (and (>= d 1) "+
                            " ".join(f"(>= (- d (* 3 {vs[i][h]})) 1)" for h in repairs)+"))")
            name = f"F{i}_{b}"
            expr = "(or "+" ".join(alts)+")" if alts else "false"
            send(f"(define-fun {name} () Bool {expr})")
            cache[i,b] = (name,len(alts))
            return cache[i,b]
        learned = set()
        best = (3**m+1,None)
        it = 0
        while True:
            maps = survivors(U)
            assert not learned.intersection(maps)
            if len(maps) < best[0]:
                best = (len(maps), [r[:] for r in U])
            if not maps:
                counts = exhaustive(U)
                assert counts[-1] == 0
                print("COUNTEREXAMPLE U =", U, "prefix counts =", counts, flush=True)
                return "counterexample", it, len(learned), best[0]
            if time.monotonic() >= deadline:
                return "budget", it, len(learned), best[0]
            # Rank survivors by the number of row disjuncts NOT already
            # refuted on this cone by exact ray tests including the tail.
            if it == 0:
                B = 1 << k
                bad,d = prefix_rays(k,neg % B)
                possible = []
                for i,order in enumerate(orders):
                    rays = [sum(1<<j for j in order[:h]) for h in range(1,k+1)]
                    row = []
                    for b in range(N):
                        L = sum((2 if sign[j]<0 else 1) for j in range(k,m)
                                if (sign[j]<0) == bool((b>>j)&1))
                        row.append(bool(L>3 or bad[rays,b%B].any()
                                        or (d[rays,b%B] > 3-L).any()))
                    possible.append(row)
            rng.shuffle(maps)
            chosen = sorted(maps, key=lambda a: sum(possible[i][b] for i,b in enumerate(a)))[:24]
            cuts = []
            for a in chosen:
                lits = [failure(i,b)[0] for i,b in enumerate(a) if possible[i][b]]
                cuts.append("(assert "+("(or "+" ".join(lits)+")" if lits else "false")+")")
            learned.update(chosen)
            ms = max(1,int(1000*(deadline-time.monotonic())))
            status = send("\n".join(cuts)+f"\n(set-option :timeout {ms})\n(check-sat)")
            it += 1
            if status != "sat":
                return status, it, len(learned), best[0]
            vals = read_model(send("(get-value ("+" ".join(v for row in vs for v in row)+"))"))
            U = []
            for row in vs:
                rr = [vals[v]*s for v,s in zip(row,sign)]
                den = math.lcm(*(x.denominator for x in rr))
                U.append([int(den*x) for x in rr])
    finally:
        delctx(ctx)

# Mixed-sign columns reduce to weak common signs as in turn 2. First two
# columns can be swapped. The uniform-tail certificate also survives any
# permutation *within the tail*, including permutations of its signs.
classes = {g for g in range(1,full) if (g & 3) != 2}
assert len(classes) == 382
remaining = classes.copy()
holes = []
for k in (6,7,8):
    if not remaining or time.monotonic() >= survey_end:
        break
    groups = {}
    for g in sorted(remaining):
        canon = (g % (1<<k)) | (((1 << (g >> k).bit_count())-1) << k)
        groups.setdefault(canon,[]).append(g)
    seq = list(groups)
    random.Random(23782+k).shuffle(seq)
    outcomes = dict(excluded=0,hole=0,budget=0)
    pairs = mx = 0
    layer_end = min(survey_end, start+({6:52,7:134,8:213}[k]))
    for g in seq:
        now = time.monotonic()
        if now >= layer_end:
            break
        status,nf,nt,p,orders = screen(k,g,min(layer_end,now+{6:1.6,7:2.4,8:4.5}[k]))
        outcomes[status] += 1
        pairs += p
        mx = max(mx,nt)
        if status == "excluded":
            remaining.difference_update(groups[g])
        elif orders is not None:
            holes.append((k,g,orders))
    print("ranked prefix",k,"groups",len(groups),"outcomes",outcomes,
          "pairs",pairs,"max types",mx,"size-9 canonical sign classes excluded",
          len(classes-remaining),"/",len(classes),flush=True)

print("EXCLUDED sign masks:",sorted(classes-remaining),flush=True)
print("NOT EXCLUDED sign masks:",sorted(remaining),flush=True)
attempts = 0
for k,g,orders in reversed(holes):
    if time.monotonic() >= end or attempts == 10:
        break
    if g not in remaining:
        continue
    ans = exact_cone(k,g,orders,min(end,time.monotonic()+7.5))
    attempts += 1
    print("original rational cuts: ranked prefix",k,"sign",g,"orders",orders,
          "status/rounds/cuts/min actual fair maps",ans,flush=True)
    if ans[0] == "counterexample":
        break
print("elapsed", round(time.monotonic()-start,1), flush=True)
```
