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

# Batch the same map cuts across sign words at (3,9). On a fixed pair of
# within-sign rank cones, a map passes for all magnitudes AND all shuffles
# iff its two worst normalized deficits sum to at most 3 in each row.
# The two maxima are independently attainable: choose top-set rays, scale
# their repairs to 1, and interleave to reach the two maximizing prefixes.
# A hole in this stronger screen goes back to individual fixed words.
m = 9
start = time.monotonic()
end = start + 274

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def maximal(fs, width):
    fs = sorted(set(fs), key=lambda x: (-x.bit_count(), x))
    nb = (width+7)//8
    a = np.frombuffer(b"".join(x.to_bytes(nb,"little") for x in fs), np.uint8)
    a = np.unpackbits(a.reshape(len(fs),nb), axis=1, bitorder="little")[:,:width].T
    inc = [int.from_bytes(b.tobytes(),"little")
           for b in np.packbits(a,axis=1,bitorder="little")]
    coords = sorted(range(width),key=lambda j:-inc[j].bit_count())
    live = (1 << len(fs))-1
    out = []
    for h,f in enumerate(fs):
        unit = 1 << h
        if not live & unit:
            continue
        out.append(f)
        sub = live
        for j in coords:
            if not (f >> j)&1:
                sub &= ~inc[j]
                if sub == unit:
                    break
        assert sub & unit
        live ^= sub
    return out

@lru_cache(None)
def scalar(k,s):
    B = 1 << k
    ix = np.arange(B,dtype=np.int16)
    d = np.zeros((B,B),np.int16)
    worst = d.copy()
    for j in range(k):
        o = (ix >> j)&1
        d += s*o[:,None]*(1-3*o[None,:])
        np.maximum(worst,d,out=worst)
    r = [0]*B
    for level in range(4):
        packed = np.packbits(worst>level,axis=1,bitorder="little")
        for h,row in enumerate(packed):
            r[h] |= int.from_bytes(row.tobytes(),"little") << (level*B)
    fam = {}
    def descend(S,f,seq):
        if S == B-1:
            fam.setdefault(f,seq)
            return
        rem = (B-1)^S
        while rem:
            v = rem & -rem
            rem ^= v
            T = S|v
            descend(T,f|r[T],seq+(v.bit_length()-1,))
    descend(0,0,())
    M = maximal(fam,4*B)
    bm = (1<<B)-1
    P = [[bm ^ ((f>>(a*B))&bm) for a in range(4)] for f in M]
    return P,[fam[f] for f in M],len(fam)

@lru_cache(None)
def partitions(k):
    return [(x,y,(1<<k)-1-x-y) for x in range(1<<k)
            for y in range(1<<k) if not x&y]

levels = list(it.product(range(4),repeat=3))
down = [sum(1<<i for i,v in enumerate(levels) if all(x<=y for x,y in zip(v,c)))
        for c in levels]

def short_menus(k,s):
    P,orders,_ = scalar(k,s)
    B = 1<<k
    cost = [[next((a for a in range(4) if (p[a]>>b)&1),4)
             for b in range(B)] for p in P]
    menus = {}
    for ids in it.product(range(len(P)),repeat=3):
        A,Bb,E = [cost[h] for h in ids]
        mask = 0
        for x,y,z in partitions(k):
            a,b,c = A[x],Bb[y],E[z]
            if max(a,b,c)<=3:
                mask |= down[(3-a)*16+(3-b)*4+3-c]
        menus.setdefault(mask,tuple(orders[h] for h in ids))
    minimal = []
    for mask in sorted(menus,key=int.bit_count):
        if not any((old & mask)==old for old in minimal):
            minimal.append(mask)
    return [(tuple(levels[t] for t in bits(mask)
                   if not any(t!=u and down[u]&(1<<t) for u in bits(mask))), menus[mask])
            for mask in minimal]

def screen(q,deadline):
    short_is_good = m-q <= q
    k = min(q,m-q)
    s = 1 if short_is_good else -1
    small = short_menus(k,s)
    K = m-k
    P,orders,nf = scalar(K,-s)
    B = 1<<K
    n = len(P)
    universe = (1<<n)-1
    transpose = [[sum(1<<i for i,p in enumerate(P) if (p[c]>>z)&1)
                  for z in range(B)] for c in range(4)]
    zs = [sorted(range(B),key=lambda z:-v[z].bit_count()) for v in transpose]
    dis = [sum(1<<y for y in range(B) if not y&z) for z in range(B)]
    total = 0
    def stats():
        return (len(small),nf,n,total)
    def hole(i,j,h,shortorders):
        L = (orders[i],orders[j],orders[h])
        return (shortorders,L) if short_is_good else (L,shortorders)

    # Sorted long-side types suffice because all label permutations of
    # short-side menus were included before inclusion minimization.
    for diagonal in (True,False):
        for i,p in enumerate(P):
            if time.monotonic() >= deadline:
                return "budget",stats(),None
            flip = [int(format(v,f"0{B}b")[::-1],2) for v in p]
            opt = [[(f>>z)&dis[z] for z in range(B)] for f in flip]
            for j in ([i] if diagonal else range(i,n)):
                if (total&127)==0 and time.monotonic()>=deadline:
                    return "budget",stats(),None
                total += 1
                targets = (1<<i) if diagonal else (universe ^ ((1<<j)-1))
                cache = {}
                for alts,ordS in small:
                    rest = targets
                    for a,b,c in alts:
                        key = 16*a+4*b+c
                        if key not in cache:
                            cover = 0
                            for z in zs[c]:
                                if (targets & ~cover) & transpose[c][z] and opt[a][z] & P[j][b]:
                                    cover |= transpose[c][z]
                                    if not targets & ~cover:
                                        break
                            cache[key] = cover
                        rest &= ~cache[key]
                        if not rest:
                            break
                    if rest:
                        h = (rest & -rest).bit_length()-1
                        return "hole",stats(),hole(i,j,h,ordS)
    return "excluded",stats(),None

def prefix_profile(order,s):
    k = len(order)
    B = 1<<k
    out = np.zeros((k+1,B),np.int16)
    ix = np.arange(B)
    top = 0
    for j in order:
        top |= 1<<j
        d = np.zeros(B,np.int16)
        for t in range(k):
            if (top>>t)&1:
                d += s*(1-3*((ix>>t)&1))
            np.maximum(out[t+1],d,out=out[t+1])
    return out

A = np.array(partitions(m),dtype=np.int16)
def fixed_words(q,hole):
    G,H = hole
    p = m-q
    z = np.arange(512)
    gp = [prefix_profile(o,1)[:,z% (1<<p)] for o in G]
    hp = [prefix_profile(o,-1)[:,z>>p] for o in H]
    remaining = []
    tested = 0
    for g in range(512):
        if g.bit_count()!=q or (g&3)==2:
            continue
        tested += 1
        bad = np.zeros((3,512),bool)
        x = y = 0
        for t in range(m):
            y += (g>>t)&1
            x = t+1-y
            for i in range(3):
                bad[i] |= gp[i][x]+hp[i][y]>3
        if not (~bad[0,A[:,0]] & ~bad[1,A[:,1]] & ~bad[2,A[:,2]]).any():
            remaining.append((g,bad))
    return tested,remaining

# Original unrelaxed QF_LRA cuts for any fixed-word rank hole.
lib = C.CDLL(ctypes.util.find_library("z3"))
def sig(name,res,*args):
    f = getattr(lib,name)
    f.restype,f.argtypes = res,list(args)
    return f
ptr,char = C.c_void_p,C.c_char_p
mkcfg = sig("Z3_mk_config",ptr)
mkctx = sig("Z3_mk_context",ptr,ptr)
delcfg = sig("Z3_del_config",None,ptr)
delctx = sig("Z3_del_context",None,ptr)
ev = sig("Z3_eval_smtlib2_string",char,ptr,char)

def verify(U):
    out = []
    for t in range(m+1):
        count = 0
        for a in it.product(range(3),repeat=t):
            ok = True
            for i,row in enumerate(U):
                total = bundle = repair = 0
                for j,r in enumerate(a):
                    v = row[j]
                    total += v
                    if r==i:
                        bundle += v
                        repair = max(repair,-v)
                    else:
                        repair = max(repair,v)
                    if 3*(bundle+repair)<total:
                        ok = False
                        break
                if not ok:
                    break
            count += ok
        out.append(count)
    return out

def rational(g,hole,possible,deadline):
    cfg = mkcfg()
    ctx = mkctx(cfg)
    delcfg(cfg)
    def send(s):
        ans = ev(ctx,s.encode()).decode().strip()
        if "(error" in ans:
            raise RuntimeError(ans)
        return ans
    try:
        cols = [[j for j in range(m) if ((g>>j)&1)==s] for s in (0,1)]
        flat = cols[0]+cols[1]
        idx = [flat.index(j) for j in range(m)]
        sg = [1-2*((g>>j)&1) for j in range(m)]
        orders = [[[cols[s][k] for k in hole[s][i]] for s in (0,1)] for i in range(3)]
        V = [[f"x{i}_{j}" for j in range(m)] for i in range(3)]
        cmd = ["(set-logic QF_LRA)"]
        U = [[0]*m for _ in range(3)]
        for i in range(3):
            for v in V[i]:
                cmd.append(f"(declare-const {v} Real)\n(assert (>= {v} 0))")
            for order in orders[i]:
                if len(order)>1:
                    cmd.append("(assert (>= "+" ".join(V[i][j] for j in order)+"))")
                for t,j in enumerate(order):
                    U[i][j] = sg[j]*(len(order)-t)
        send("\n".join(cmd))
        defined = set()
        def literal(i,b):
            name = f"F{i}_{b}"
            if name in defined:
                return name
            alts,terms,adverse = [],[],set()
            load = 0
            for j,v in enumerate(V[i]):
                o = (b>>idx[j])&1
                c = sg[j]*(1-3*o)
                terms.append(f"(* {c} {v})" if c>0 else f"(* (- {-c}) {v})")
                if c>0:
                    adverse.add(j)
                    load += c
                if load<=3:
                    continue
                hi = [next((u for u in order if u in adverse),None) for order in orders[i]]
                alts.append("(let ((d (+ "+" ".join(terms)+"))) (and (>= d 1) "+
                            " ".join(f"(>= (- d (* 3 {V[i][u]})) 1)"
                                     for u in hi if u is not None)+"))")
            expr = "(or "+" ".join(alts)+")" if alts else "false"
            send(f"(define-fun {name} () Bool {expr})")
            defined.add(name)
            return name
        learned = set()
        rng = random.Random(23782+g)
        rounds = 0
        while time.monotonic()<deadline:
            passing = []
            for row in U:
                states = [(0,0,0)]
                for j,v in enumerate(row):
                    nxt = []
                    for b,d,r in states:
                        for o in (0,1):
                            nd = d+(1-3*o)*v
                            nr = max(r,-v if o else v)
                            if nd<=3*nr:
                                nxt.append((b|(o<<idx[j]),nd,nr))
                    states = nxt
                p = np.zeros(512,bool)
                p[[b for b,_,_ in states]] = True
                passing.append(p)
            ids = np.flatnonzero(passing[0][A[:,0]] & passing[1][A[:,1]] & passing[2][A[:,2]])
            if not len(ids):
                counts = verify(U)
                assert counts[-1]==0
                print("COUNTEREXAMPLE U",U,"counts",counts,flush=True)
                return "counterexample",rounds,len(learned)
            ids = ids.tolist()
            assert learned.isdisjoint(ids)
            rng.shuffle(ids)
            selected = sorted(ids,key=lambda a:sum(int(possible[i,A[a,i]]) for i in range(3)))[:18]
            cs = []
            for a in selected:
                lits = [literal(i,int(A[a,i])) for i in range(3) if possible[i,A[a,i]]]
                cs.append("(assert "+("(or "+" ".join(lits)+")" if lits else "false")+")")
            learned.update(selected)
            ms = max(1,int(1000*(deadline-time.monotonic())))
            ans = send("\n".join(cs)+f"\n(set-option :timeout {ms})\n(check-sat)")
            rounds += 1
            if ans!="sat":
                return ans,rounds,len(learned)
            tok = iter(re.findall(r"\(|\)|[^\s()]+",send("(get-value ("+
                       " ".join(v for row in V for v in row)+"))")))
            def read(t):
                if t!="(":
                    return t
                seq = []
                while (u:=next(tok))!=")":
                    seq.append(read(u))
                return seq
            def rat(x):
                if isinstance(x,str):
                    return Fraction(x)
                if x[0]=="-":
                    return -rat(x[1])
                assert x[0]=="/"
                return rat(x[1])/rat(x[2])
            vals = {v:rat(x) for v,x in read(next(tok))}
            for i in range(3):
                r = [sg[j]*vals[v] for j,v in enumerate(V[i])]
                den = math.lcm(*(x.denominator for x in r))
                U[i] = [int(den*x) for x in r]
        return "budget",rounds,len(learned)
    finally:
        delctx(ctx)

jobs = []
for q in (4,5,3,6,2,7,1,8):
    now = time.monotonic()
    if now >= start+225:
        break
    st,stats,hole = screen(q,min(start+225,now+25))
    print("chore count",q,st,"minimal short menus/long families/maximal/pairs",stats,
          "seconds",round(time.monotonic()-now,2),flush=True)
    if hole:
        tested,rem = fixed_words(q,hole)
        print("  one rank triple:",hole,"fixed canonical words excluded on it",
              tested-len(rem),"/",tested,"still needing LRA",[g for g,_ in rem],flush=True)
        jobs.extend((g,hole,bad) for g,bad in rem)
random.Random(6123782).shuffle(jobs)
for g,hole,bad in jobs:
    if time.monotonic()>=end-1:
        break
    ans = rational(g,hole,bad,min(end,time.monotonic()+5))
    print("fixed-word cone LRA",g,ans,flush=True)
    if ans[0]=="counterexample":
        break
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
