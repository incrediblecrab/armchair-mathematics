```python
import ctypes as C
import ctypes.util
import itertools
import math
import random
import time
from functools import lru_cache

import numpy as np

# Continue (3,9). Rank goods only against goods and chores only against
# chores. Keep the two scales independent; test each recipient-map cut
# over the resulting product of cones, without imposing a magnitude bound.
m, N, full = 9, 512, 511
ALL = (1 << N)-1
start = time.monotonic()
end = start+274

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

@lru_cache(maxsize=12)
def scalar_profiles(k, sign):
    # On a top-set indicator the utility deficit is an integer. The maximum
    # positive deficit per unit of allowed repair is attained on one such
    # indicator: top-set rays with no repair contribute nonpositive deficit,
    # and the weights of rays with repair sum to the repair itself.
    B = 1 << k
    ix = np.arange(B,dtype=np.int16)
    ray = np.zeros((B,k+1,B),np.int16)
    for j in range(k):
        o = (ix >> j)&1
        ray[:,j+1,:] = ray[:,j,:]+sign*o[:,None]*(1-3*o[None,:])
    ray = np.clip(ray,0,4).astype(np.uint8)
    orders = np.asarray(list(itertools.permutations(range(k))),dtype=np.int16)
    top = np.zeros(len(orders),np.int16)
    out = np.zeros((len(orders),k+1,B),np.uint8)
    for h in range(k):
        top |= 1 << orders[:,h]
        np.maximum(out,ray[top],out=out)
    return out

disjoint = [sum(1 << y for y in range(N) if not y & z) for z in range(N)]

def families(g):
    q = g.bit_count()
    p = m-q
    G,H = scalar_profiles(p,1),scalar_profiles(q,-1)
    # Compact ownership bits: goods in increasing arrival order in low p
    # bits, chores in increasing arrival order in the remaining bits.
    # A row mask passes for EVERY pair of magnitude vectors of these ranks
    # iff max_good_deficit + max_chore_deficit <= 3 at EVERY prefix.
    # For necessity scale attaining nonzero indicators to the same repair 1.
    hp = hq = 0
    times = []
    for j in range(m):
        hq += (g >> j)&1
        hp = j+1-hq
        if hp+2*hq > 3:
            times.append((hp,hq))
    fs = set()
    for lo in range(0,len(G),max(1,768//len(H))):
        chunk = G[lo:lo+max(1,768//len(H))]
        bad = np.zeros((len(chunk),len(H),1<<q,1<<p),bool)
        for t,s in times:
            bad |= (chunk[:,None,t,None,:]+H[None,:,s,:,None]) > 3
        packed = np.packbits(bad.reshape(-1,N),axis=1,bitorder="little")
        fs.update(int.from_bytes(row.tobytes(),"little") for row in packed)
    fs = sorted(fs,key=lambda x:(-x.bit_count(),x))
    incidence = transpose(fs,N)
    coords = sorted(range(N),key=lambda x:-incidence[x].bit_count())
    live = (1 << len(fs))-1
    maximal = []
    for i,f in enumerate(fs):
        unit = 1 << i
        if not live & unit:
            continue
        maximal.append(f)
        sub = live
        for b in coords:
            if not (f >> b)&1:
                sub &= ~incidence[b]
                if sub == unit:
                    break
        assert sub & unit
        live ^= sub
    assert not live
    return len(fs),[ALL ^ f for f in maximal]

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

class RowCuts:
    def __init__(self,g):
        cfg = mkcfg()
        self.ctx = mkctx(cfg)
        delcfg(cfg)
        self.defined = set()
        self.g = g
        self.p = m-g.bit_count()
        self.choremask = full ^ ((1<<self.p)-1)
        self.improve = [sum(1 << (b ^ (1<<j)) for j in range(m)
                            if not ((b^self.choremask) >> j)&1) for b in range(N)]
        self.statuses = {}
        self.cores = []
        self.evals = 0
        self.send("(set-option :produce-unsat-cores true)\n(set-logic QF_LRA)\n"+
                  "\n".join(f"(declare-const v{j} Real)\n(assert (>= v{j} 0))"
                            for j in range(m)))

    def send(self,s):
        out = ev(self.ctx,s.encode()).decode().strip()
        if "(error" in out:
            raise RuntimeError(out)
        return out

    def define(self,b):
        terms,rep,alts = [],[],[]
        load = hp = hq = 0
        for j in range(m):
            chore = (self.g >> j)&1
            index = self.p+hq if chore else hp
            hq += chore
            hp += 1-chore
            o = (b >> index)&1
            c = (1-2*chore)*(1-3*o)
            v = f"v{j}"
            terms.append(v if c==1 else f"(* 2 {v})" if c==2 else
                         f"(* (- {-c}) {v})")
            if c > 0:
                rep.append(v)
                load += c
            if load > 3:
                d = "(+ "+" ".join(terms)+")"
                alts.append("(let ((d "+d+")) (and (>= d 1) "+
                            " ".join(f"(>= (- d (* 3 {r})) 1)" for r in rep)+"))")
        name = f"F{b}"
        expr = "(or "+" ".join(alts)+")" if alts else "false"
        self.send(f"(define-fun {name} () Bool {expr})\n(declare-const A{b} Bool)\n"
                  f"(assert (=> A{b} {name}))")
        self.defined.add(b)

    def universally_covered(self,menu,deadline):
        # The first two row masks of each map pass on their entire cones.
        # Its cut therefore forces failure of the remaining ownership mask.
        # If some previously impossible set is dominated by this menu,
        # the same contradiction applies (the menu is downward closed).
        if any(not c & ~menu for c in self.cores):
            return True
        if menu in self.statuses:
            return self.statuses[menu] == "unsat"
        if not menu or time.monotonic() >= deadline:
            return False
        maximal = [b for b in bits(menu) if not self.improve[b] & menu]
        for b in maximal:
            if b not in self.defined:
                self.define(b)
        ms = max(1,min(450,int(1000*(deadline-time.monotonic()))))
        st = self.send(f"(set-option :timeout {ms})\n(check-sat-assuming ("+
                       " ".join(f"A{b}" for b in maximal)+"))")
        self.evals += 1
        self.statuses[menu] = st
        if st != "unsat":
            return False
        import re
        core = sum(1 << int(x) for x in re.findall(r"A(\d+)",self.send("(get-unsat-core)")))
        assert core and not core & ~menu
        self.cores.append(core)
        return True

    def close(self):
        delctx(self.ctx)

def screen(g,deadline):
    nf,P = families(g)
    n = len(P)
    passes = transpose(P,N)
    zs = sorted(range(N),key=lambda z:-passes[z].bit_count())
    reverse = [int(format(x,"0512b")[::-1],2) for x in P]
    universe = (1 << n)-1
    opts_cache = {}
    def options(i):
        if i not in opts_cache:
            opts_cache[i] = [(reverse[i] >> z) & disjoint[z] for z in range(N)]
        return opts_cache[i]
    menu_cache = {}
    def menu(i,j):
        i,j = min(i,j),max(i,j)
        if (i,j) not in menu_cache:
            a = options(i)
            q = P[j]
            menu_cache[i,j] = sum(1 << z for z in range(N) if q & a[z])
        return menu_cache[i,j]
    pairs = holes = 0
    s = None
    def result(status,detail=None):
        return status,(nf,n,pairs,holes,0 if s is None else s.evals,
                       0 if s is None else len(s.cores)),detail
    try:
        # Early test of diagonal holes avoids spending a full sweep on
        # classes where even the unrestricted one-row relaxation is SAT.
        for i in range(n):
            if not any((P[i] >> z)&1 and (reverse[i] >> z) & disjoint[z] & P[i]
                       for z in zs):
                if s is None:
                    s = RowCuts(g)
                if not s.universally_covered(menu(i,i),deadline):
                    return result("unresolved-diagonal",i)
        for i in range(n):
            options_i = options(i)
            oz = [(options_i[z],passes[z]) for z in zs if options_i[z] and passes[z]]
            for j in range(i,n):
                if (pairs & 255)==0 and time.monotonic() >= deadline:
                    return result("budget")
                pairs += 1
                rest = universe ^ ((1<<j)-1)
                q = P[j]
                for opt,cover in oz:
                    if rest & cover and opt & q:
                        rest &= ~cover
                        if not rest:
                            break
                if not rest:
                    continue
                holes += rest.bit_count()
                if s is None:
                    s = RowCuts(g)
                if s.universally_covered(menu(i,j),deadline):
                    continue
                for h in bits(rest):
                    if not (s.universally_covered(menu(i,h),deadline)
                            or s.universally_covered(menu(j,h),deadline)):
                        return result("unresolved-triple",(i,j,h))
        return result("excluded")
    finally:
        if s is not None:
            s.close()

classes = [g for g in range(1,full) if (g & 3)!=2 and 3<=g.bit_count()<=6]
random.Random(90123782).shuffle(classes)
by_status = {}
totals = [0]*6
for g in classes:
    if time.monotonic() >= end:
        break
    st,stats,detail = screen(g,min(end,time.monotonic()+3.8))
    by_status.setdefault(st,[]).append(g)
    totals = [x+y for x,y in zip(totals,stats)]
    if len(by_status[st]) <= 3:
        print("sign",g,st,"families/maximal/pairs/raw holes/row checks/cores",stats,
              "unresolved",detail,flush=True)
print("exactly excluded at (3,9):",sorted(by_status.get("excluded",[])),flush=True)
print("coverage",{k:len(v) for k,v in by_status.items()},"out of",len(classes),
      "sum of statistics",totals,"elapsed",round(time.monotonic()-start,1),flush=True)
```
