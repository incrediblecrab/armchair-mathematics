```python
import ctypes as C
import ctypes.util
import itertools as it
import math
import random
import re
import time
from fractions import Fraction
from functools import lru_cache

import numpy as np

# Batch necessary recipient-map cuts over all interleavings at (3,9).
# If the goods and chore submaps satisfy D_s <= c_s R_s in every row
# and prefix, with c_goods+c_chores <= 3 rowwise, their combined map
# passes the ORIGINAL test: D <= 3 max(R_goods,R_chores).
# Use rank cones only on the shorter stream. On the longer stream keep
# all three numerical rows unrestricted and learn cuts from actual maps.

start = time.monotonic()
end = start + 272
levels = list(it.product(range(4), repeat=3))
perms = list(it.permutations(range(3)))
down = [sum(1 << j for j,w in enumerate(levels) if all(x<=y for x,y in zip(w,v)))
        for v in levels]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

@lru_cache(None)
def parts(k):
    f = (1<<k)-1
    return np.array([(x,y,f^x^y) for x in range(f+1)
                     for y in range(f+1) if not x&y], dtype=np.int16)

def short_menus(k,s):
    B = 1<<k
    M = np.arange(B,dtype=np.int16)
    rays = np.zeros((B,B),np.int16)
    d = rays.copy()
    for j in range(k):
        o = (M>>j)&1
        d += s*o[:,None]*(1-3*o[None,:])
        np.maximum(rays,d,out=rays)
    prof = {}
    for order in it.permutations(range(k)):
        T = 0
        v = np.zeros(B,np.int16)
        for j in order:
            T |= 1<<j
            np.maximum(v,rays[T],out=v)
        v = np.minimum(v,4)
        prof.setdefault(tuple(v.tolist()),order)
    # On a top-set ray with R=0 the deficit is nonpositive; on all other
    # rays R=1. Hence these integer upper bounds apply on the whole cone.
    prof = [np.array(v) for v in prof if not any(
        v!=w and all(x<=y for x,y in zip(v,w)) for w in prof)]
    A = parts(k)
    indexed = [[p[A[:,i]] for p in prof] for i in range(3)]
    menus = set()
    for x,y,z in it.product(*indexed):
        ok = (x<4)&(y<4)&(z<4)
        ids = np.unique(16*(3-x[ok])+4*(3-y[ok])+3-z[ok])
        menu = 0
        for j in ids:
            menu |= down[int(j)]
        menus.add(menu)
    minimal = [u for u in menus if not any(v!=u and not v & ~u for v in menus)]
    reps = {}
    for u in minimal:
        ant = tuple(levels[j] for j in bits(u)
                    if not any(j!=h and (down[h]>>j)&1 for h in bits(u)))
        key = min(tuple(sorted(tuple(v[h] for h in p) for v in ant)) for p in perms)
        reps[key] = True
    return len(minimal),list(reps)

lib = C.CDLL(ctypes.util.find_library("z3"))
def sig(name,result,*args):
    f = getattr(lib,name)
    f.restype,f.argtypes = result,list(args)
    return f
ptr,char = C.c_void_p,C.c_char_p
mkcfg = sig("Z3_mk_config",ptr)
mkctx = sig("Z3_mk_context",ptr,ptr)
delcfg = sig("Z3_del_config",None,ptr)
delctx = sig("Z3_del_context",None,ptr)
ev = sig("Z3_eval_smtlib2_string",char,ptr,char)

def numerical_caps(row,s):
    # Smallest integer cap in 0..3, or 4 if none works. Python integers.
    state = [(0,0,0)]
    for v in row:
        v *= s
        nxt = [None]*(2*len(state))
        for b,(d,r,c) in enumerate(state):
            for o in (0,1):
                nd = d+(1-3*o)*v
                nr = max(r,-v if o else v)
                assert nr or nd<=0
                nc = max(c,0 if nd<=0 else min(4,(nd+nr-1)//nr))
                nxt[b+o*len(state)] = (nd,nr,nc)
        state = nxt
    return np.array([c for _,_,c in state],np.int8)

def solve(k,s,menu,deadline):
    cfg = mkcfg()
    ctx = mkctx(cfg)
    delcfg(cfg)
    def send(text):
        out = ev(ctx,text.encode()).decode().strip()
        if "(error" in out:
            raise RuntimeError(out)
        return out
    def model(names):
        text = send("(get-value ("+" ".join(names)+"))")
        toks = iter(re.findall(r"\(|\)|[^\s()]+",text))
        def read(t):
            if t!="(":
                return t
            q = []
            while (v:=next(toks))!=")":
                q.append(read(v))
            return q
        def frac(x):
            if isinstance(x,str):
                return Fraction(x)
            if x[0]=="-":
                return -frac(x[1])
            assert x[0]=="/"
            return frac(x[1])/frac(x[2])
        return {v:frac(x) for v,x in read(next(toks))}
    try:
        vs = [[f"x{i}_{j}" for j in range(k)] for i in range(3)]
        names = sum(vs,[])
        send("(set-logic QF_LRA)\n"+"\n".join(
            f"(declare-const {v} Real)\n(assert (>= {v} 0))" for v in names))
        # Row scaling is free; by continuity, any finite conjunction of
        # strict failures persists under perturbing zero entries upwards.
        # Set the first magnitude in each row to 1 and retain STRICT tests.
        send("\n".join(f"(assert (= {v[0]} 1))" for v in vs))
        symmetric = all(tuple(sorted(tuple(c[h] for h in p) for c in menu)) ==
                        tuple(sorted(menu)) for p in perms)
        if symmetric:
            send("(assert (<= x0_1 x1_1 x2_1))")
        @lru_cache(None)
        def literal(i,b,c):
            terms,rep,alts = [],[],[]
            load = 0
            for j,v in enumerate(vs[i]):
                o = (b>>j)&1
                w = s*(1-3*o)
                coef = str(w) if w>0 else f"(- {-w})"
                terms.append(f"(* {coef} {v})")
                if w>0:
                    load += w
                    rep.append(v)
                if load<=c:
                    continue
                d = "(+ "+" ".join(terms)+")"
                exp = "(> d 0)" if c==0 else "(and "+" ".join(
                    f"(> d (* {c} {r}))" for r in rep)+")"
                alts.append("(let ((d "+d+")) "+exp+")")
            if not alts:
                return None
            name = f"F{i}_{b}_{c}"
            send(f"(define-fun {name} () Bool (or "+" ".join(alts)+"))")
            return name
        A = parts(k)
        caps = np.asarray(menu,np.int16)
        # Exact globally possible failure disjuncts, before learning cuts.
        maxload = np.array([(k-b.bit_count()) if s==1 else 2*b.bit_count()
                            for b in range(1<<k)],np.int16)
        loads = maxload[A]
        num = (loads[:,None,:]>caps[None,:,:]).sum(axis=2)
        U = [[1]*k for _ in range(3)]
        rng = random.Random(261123782+10*k+s)
        cutids = set()
        rounds = 0
        best = len(A)+1
        while True:
            cs = np.stack([numerical_caps(row,s)[A[:,i]] for i,row in enumerate(U)],axis=1)
            ok = (cs[:,None,:]<=caps[None,:,:]).all(axis=2)
            aa,cc = np.nonzero(ok)
            count = int(ok.any(axis=1).sum())
            best = min(best,count)
            if not count:
                return "cap-screen-insufficient",rounds,len(cutids),best,U
            if time.monotonic()>=deadline:
                return "budget",rounds,len(cutids),best,None
            pairs = list(zip(aa.tolist(),cc.tolist()))
            assert cutids.isdisjoint(pairs)
            rng.shuffle(pairs)
            pairs.sort(key=lambda t:(num[t],int(np.maximum(loads[t[0]]-caps[t[1]],0).sum())))
            chosen = pairs[:32]
            cuts = []
            for a,h in chosen:
                lits = [literal(i,int(b),c) for i,(b,c) in enumerate(zip(A[a],menu[h]))]
                lits = [v for v in lits if v is not None]
                cuts.append("(assert "+("(or "+" ".join(lits)+")" if lits else "false")+")")
            cutids.update(chosen)
            ms = max(1,min(9500,int(1000*(deadline-time.monotonic()))))
            status = send("\n".join(cuts)+f"\n(set-option :timeout {ms})\n(check-sat)")
            rounds += 1
            if status!="sat":
                return status,rounds,len(cutids),best,None
            vals = model(names)
            for i,row in enumerate(vs):
                den = math.lcm(*(vals[v].denominator for v in row))
                U[i] = [int(den*vals[v]) for v in row]
    finally:
        delctx(ctx)

excluded = []
for ix,q in enumerate((4,5,3,6,2,7,1,8)):
    if time.monotonic()>=end:
        break
    k = min(q,9-q)
    short_sign = -1 if q==k else 1
    nmin,menus = short_menus(k,short_sign)
    print("chore count",q,"short rank menus/minimal up to row labels",nmin,len(menus),
          "long-side maximal cap alternatives",menus,flush=True)
    complete = True
    localend = min(end,time.monotonic()+(end-time.monotonic())/(8-ix))
    for j,menu in enumerate(menus):
        ans = solve(9-k,-short_sign,menu,
                    min(localend,time.monotonic()+(localend-time.monotonic())/(len(menus)-j)))
        print("  pure-side exact cuts: status/rounds/cuts/min passing submaps/model",ans,flush=True)
        if ans[0]!="unsat":
            complete = False
            break
    if complete:
        excluded.append(q)
print("All (3,9) common-sign words excluded for these chore counts:",excluded,
      "including every interleaving, with unbounded rational magnitudes.",
      "A cap-screen-insufficient model is not a mixed-manna counterexample.",flush=True)
```
