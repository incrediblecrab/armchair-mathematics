```python
import ctypes as C
import ctypes.util
import itertools
import time
from collections import Counter, defaultdict
import numpy as np

start = time.monotonic()
end = start + 274
m, N, full = 8, 256, 255
ALL = (1 << N) - 1
own = np.array([[(b >> j) & 1 for b in range(N)] for j in range(m)], np.int16)
disjoint = [sum(1 << y for y in range(N) if not y & z) for z in range(N)]
def bits(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v
def transpose(rows, width):
    k = (width+7)//8
    a = np.frombuffer(b"".join(x.to_bytes(k,"little") for x in rows),np.uint8)
    a = np.unpackbits(a.reshape(len(rows),k),axis=1,bitorder="little")[:,:width].T
    return [int.from_bytes(b.tobytes(),"little")
            for b in np.packbits(a,axis=1,bitorder="little")]

lib = C.CDLL(ctypes.util.find_library("z3"))
def bind(name, result, *args):
    f = getattr(lib,name)
    f.restype, f.argtypes = result, list(args)
    return f
ptr,char = C.c_void_p,C.c_char_p
mkcfg = bind("Z3_mk_config",ptr)
mkctx = bind("Z3_mk_context",ptr,ptr)
delcfg = bind("Z3_del_config",None,ptr)
delctx = bind("Z3_del_context",None,ptr)
ev = bind("Z3_eval_smtlib2_string",char,ptr,char)
def context():
    c = mkcfg()
    x = mkctx(c)
    delcfg(c)
    return x
def send(ctx,s):
    out = ev(ctx,s.encode()).decode().strip()
    if "(error" in out:
        raise RuntimeError(out)
    return out

def maximal_sets(fs):
    fs = sorted(set(fs),key=int.bit_count,reverse=True)
    incidence = transpose(fs,N)
    coords = sorted(range(N),key=lambda x:-incidence[x].bit_count())
    live = (1 << len(fs))-1
    maximal = []
    for h,f in enumerate(fs):
        unit = 1 << h
        if not live & unit:
            continue
        maximal.append(f)
        sub = live
        for x in coords:
            if not (f >> x)&1:
                sub &= ~incidence[x]
                if sub == unit:
                    break
        assert sub & unit
        live ^= sub
    return maximal

def run(neg, deadline):
    sign = [1-2*((neg>>j)&1) for j in range(m)]
    d = np.zeros((N,N),np.int16)
    bad = np.zeros((N,N),bool)
    for j in range(m):
        d += sign[j]*own[j,:,None]*(1-3*own[j,None,:])
        bad |= d > 3
    ray = [int.from_bytes(b.tobytes(),"little")
           for b in np.packbits(bad,axis=1,bitorder="little")]
    fam = Counter()
    def descend(S,f):
        if S == full:
            fam[f] += 1
            return
        rem = full ^ S
        while rem:
            v = rem & -rem
            rem ^= v
            T = v|S
            descend(T, f|ray[T])
    descend(0,0)
    assert sum(fam.values()) == 40320
    M = maximal_sets(fam)
    P = [ALL ^ f for f in M]
    types = len(P)
    passes = transpose(P,N)
    zs = sorted(range(N),key=lambda z:-passes[z].bit_count())
    flip = [int(format(p,"0256b")[::-1],2) for p in P]
    opts = [[(flip[i]>>z) & disjoint[z] for z in range(N)] for i in range(types)]
    # For each ordered cone triple, look for a map passing the first two
    # cones universally. Every such map forces a single-row failure cut
    # on the third row of any counterexample in the triple.
    hard = []
    universe = (1 << types)-1
    for i in range(types):
        options = [(opts[i][z],passes[z]) for z in zs if opts[i][z] and passes[z]]
        for j in range(i,types):
            q = P[j]
            rest = universe ^ ((1<<j)-1)
            for o,cover in options:
                if rest & cover and o & q:
                    rest &= ~cover
                    if not rest:
                        break
            if rest:
                hard.extend((i,j,k) for k in bits(rest))
    print("class",neg,"rank families",len(fam),"maximal",types,
          "unresolved sorted maximal triples",len(hard),
          "distinct types in holes",len({i for a in hard for i in a}),flush=True)
    if not hard:
        return True

    # Dropping from the forced list any mask dominated by a more favorable
    # mask is lossless: receiving a good / avoiding a chore cannot reduce
    # (owned utility + best repair). Equality is allowed in the pass test.
    supers = []
    for b in range(N):
        fav = b ^ neg
        supers.append(sum(1<<c for c in range(N)
                          if c != b and ((c^neg) & fav) == fav))
    menu_cache = {}
    def menu(i,j):
        key = tuple(sorted((i,j)))
        if key not in menu_cache:
            q = P[j]
            masks = sum(1<<z for z in range(N) if opts[i][z] & q)
            menu_cache[key] = sum(1<<z for z in bits(masks) if not supers[z] & masks)
        return menu_cache[key]
    triples = [(a,tuple(menu(a[(h+1)%3],a[(h+2)%3]) for h in range(3))) for a in hard]
    frequency = Counter(x for _,menus in triples for x in set(menus))
    print("class",neg,"distinct forced-mask menus",len(frequency),
          "menu size range",min(x.bit_count() for x in frequency),
          max(x.bit_count() for x in frequency),flush=True)

    # Exact LRA for just the designated third row, without ANY magnitude
    # order constraint. UNSAT for a menu eliminates every triple using it.
    ctx = context()
    try:
        vs = [f"v{j}" for j in range(m)]
        decl = [f"(declare-const {v} Real)\n(assert ({'>=' if s>0 else '<='} {v} 0))"
                for v,s in zip(vs,sign)]
        defs = []
        for b in range(N):
            terms,rep,alts = [],[],[]
            for j,(s,v) in enumerate(zip(sign,vs)):
                o = (b>>j)&1
                terms.append(f"(* (- 2) {v})" if o else v)
                if (s < 0) == bool(o):
                    rep.append(f"(* (- 3) {v})" if o else f"(* 3 {v})")
                # Sum of the positive deficit coefficients on eligible items.
                if sum((1+((b>>k)&1)) for k in range(j+1)
                       if (sign[k]<0) == bool((b>>k)&1)) <= 3:
                    continue
                alts.append("(let ((d (+ "+" ".join(terms)+"))) (and (>= d 1) "+
                            " ".join("(>= (- d "+r+") 1)" for r in rep)+"))")
            expr = "(or "+" ".join(alts)+")" if alts else "false"
            defs.append(f"(define-fun F{b} () Bool {expr})")
        send(ctx,"(set-logic QF_LRA)\n"+"\n".join(decl+defs))
        impossible = []
        sat = []
        unknown = []
        tested = set()
        residual = triples
        while residual and time.monotonic() < deadline:
            freq = Counter(x for _,menus in residual for x in set(menus) if x not in tested)
            if not freq:
                break
            menu_bits = max(freq,key=lambda x:(freq[x],-x.bit_count()))
            tested.add(menu_bits)
            ms = max(1,min(2500,int(1000*(deadline-time.monotonic()))))
            cmd = f"(push)\n(set-option :timeout {ms})\n" + "\n".join(
                f"(assert F{b})" for b in bits(menu_bits)) + "\n(check-sat)"
            status = send(ctx,cmd)
            send(ctx,"(pop)")
            if status == "unsat":
                impossible.append(menu_bits)
                # Additional cuts cannot restore feasibility.
                residual = [(a,menus) for a,menus in residual
                            if not any((x & menu_bits) == menu_bits for x in menus)]
            elif status == "sat":
                sat.append(menu_bits)
            else:
                unknown.append(menu_bits)
        print("class",neg,"row-LRA unsat/sat/unknown",len(impossible),len(sat),len(unknown),
              "remaining maximal triples",len(residual),
              "smallest unsat menu",min((list(bits(x)) for x in impossible),key=len,default=None),
              flush=True)
        if residual:
            counts = Counter(i for a,_ in residual for i in set(a))
            print("class",neg,"residual type count",len(counts),
                  "sample residual",residual[0][0],
                  "its forced menus",[list(bits(x)) for x in residual[0][1]],flush=True)
        return not residual
    finally:
        delctx(ctx)

results = []
for k,g in enumerate((251,247,191)):
    now = time.monotonic()
    if now >= end:
        break
    results.append((g,run(g,now+(end-now)/(3-k))))
print("completed exclusions:",results,"seconds",round(time.monotonic()-start,1),flush=True)
```
