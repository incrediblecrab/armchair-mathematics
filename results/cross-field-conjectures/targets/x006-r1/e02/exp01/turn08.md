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
from pysat.solvers import Minisat22

# Use the original map cuts at (3,9), without requiring one allocation to
# work for an entire rank cone. SAT chooses the row that must fail a cut;
# exact one-row LRA checks whether those failure choices can coexist.
m, N, full = 9, 512, 511
A = np.array([(x,y,full^x^y) for x in range(N) for y in range(N) if not x&y],
             dtype=np.int16)
assert len(A) == 3**m
start = time.monotonic()
end = start + 273

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

@lru_cache(maxsize=12)
def rays(k,s):
    B = 1<<k
    ix = np.arange(B,dtype=np.int16)
    ray = np.zeros((B,k+1,B),np.int16)
    for j in range(k):
        o = (ix>>j)&1
        ray[:,j+1] = ray[:,j]+s*o[:,None]*(1-3*o[None,:])
    ray = np.clip(ray,0,4).astype(np.uint8)
    seq = np.array(list(it.permutations(range(k))),np.int16)
    top = np.zeros(len(seq),np.int16)
    out = np.zeros((len(seq),k+1,B),np.uint8)
    for j in range(k):
        top |= 1<<seq[:,j]
        np.maximum(out,ray[top],out=out)
    return out

def rank_filter(g):
    # For each ownership mask b, a bitset of all within-sign rank pairs
    # where b can fail. Intersection empty is a sound row conflict. A
    # nonempty intersection is *not* accepted as a numerical witness.
    gc = list(bits(full^g))
    hc = list(bits(g))
    p,q = len(gc),len(hc)
    G,H = rays(p,1),rays(q,-1)
    families = set()
    for lo in range(0,len(G),max(1,768//len(H))):
        chunk = G[lo:lo+max(1,768//len(H))]
        bad = np.zeros((len(chunk),len(H),1<<q,1<<p),bool)
        x = y = 0
        for j in range(m):
            y += (g>>j)&1
            x = j+1-y
            if x+2*y>3:
                bad |= chunk[:,None,x,None,:]+H[None,:,y,:,None]>3
        families.update(bytes(v) for v in np.packbits(bad.reshape(-1,N),axis=1,bitorder="little"))
    n = len(families)
    a = np.frombuffer(b"".join(sorted(families)),np.uint8).reshape(n,N//8)
    a = np.unpackbits(a,axis=1,bitorder="little").T
    inc = [int.from_bytes(bytes(v),"little") for v in np.packbits(a,axis=1,bitorder="little")]
    positions = gc+hc
    return n,[inc[sum(((b>>j)&1)<<i for i,j in enumerate(positions))] for b in range(N)]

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

class Arithmetic:
    def __init__(self,g):
        cfg = mkcfg()
        self.ctx = mkctx(cfg)
        delcfg(cfg)
        self.g = g
        self.defined = set()
        self.send("(set-option :produce-unsat-cores true)\n(set-logic QF_LRA)\n"+
                  "\n".join(f"(declare-const v{j} Real)\n(assert (>= v{j} 0))" for j in range(m)))

    def send(self,s):
        out = ev(self.ctx,s.encode()).decode().strip()
        if "(error" in out:
            raise RuntimeError(out)
        return out

    def define(self,b):
        if b in self.defined:
            return
        terms,rep,alts = [],[],[]
        load = 0
        for j in range(m):
            v = f"v{j}"
            c = (1-2*((self.g>>j)&1))*(1-3*((b>>j)&1))
            terms.append(f"(* {c} {v})" if c>0 else f"(* (- {-c}) {v})")
            if c>0:
                rep.append(v)
                load += c
            if load<=3:
                continue
            alts.append("(let ((d (+ "+" ".join(terms)+"))) (and (>= d 1) "+
                        " ".join(f"(>= (- d (* 3 {r})) 1)" for r in rep)+"))")
        cond = "(or "+" ".join(alts)+")" if alts else "false"
        self.send(f"(declare-const f{b} Bool)\n(assert (=> f{b} {cond}))")
        self.defined.add(b)

    def test(self,S,ms):
        if not S:
            return "sat",[0]*m
        for b in S:
            self.define(b)
        st = self.send(f"(set-option :timeout {ms})\n(check-sat-assuming ("+
                       " ".join(f"f{b}" for b in S)+"))")
        if st=="unsat":
            core = tuple(int(v) for v in re.findall(r"f(\d+)",self.send("(get-unsat-core)")))
            assert core and set(core)<=set(S)
            return st,core
        if st!="sat":
            return st,None
        toks = iter(re.findall(r"\(|\)|[^\s()]+",self.send("(get-value ("+
                       " ".join(f"v{j}" for j in range(m))+"))")))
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
        vals = {v:frac(x) for v,x in read(next(toks))}
        r = [vals[f"v{j}"]*(1-2*((self.g>>j)&1)) for j in range(m)]
        den = math.lcm(*(x.denominator for x in r))
        return st,[int(den*x) for x in r]

    def close(self):
        delctx(self.ctx)

def failure_set(row):
    d,r = [0],[0]
    bad = [False]
    for v in row:
        nd = [x+v for x in d]+[x-2*v for x in d]
        nr = [max(x,v) for x in r]+[max(x,-v) for x in r]
        bad = [f or x>3*y for f,x,y in zip(bad+bad,nd,nr)]
        d,r = nd,nr
    return sum(1<<j for j,f in enumerate(bad) if f)

def verify(U):
    out = []
    for t in range(m+1):
        count = 0
        for a in it.product(range(3),repeat=t):
            good = True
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
                        good = False
                        break
                if not good:
                    break
            count += good
        out.append(count)
    return out

def run(g,deadline):
    n,inc = rank_filter(g)
    everything = (1<<n)-1
    V = lambda i,b: 1+i*N+b
    rng = random.Random(261123782+g)
    S = Minisat22()
    L = Arithmetic(g)
    rankcores = lracores = checks = models = matrices = 0
    best = len(A)+1
    cuts = set()
    rowbank = []
    cores = set()
    def forbid(bs):
        key = tuple(sorted(bs))
        if key in cores:
            return False
        cores.add(key)
        for i in range(3):
            S.add_clause([-V(i,b) for b in key])
        return True
    def addcuts(ids):
        for a in ids:
            if a not in cuts:
                cuts.add(a)
                S.add_clause([V(i,int(b)) for i,b in enumerate(A[a])])
    def stats():
        return dict(map_cuts=len(cuts),boolean_models=models,rank_cores=rankcores,
                    arithmetic_cores=lracores,arithmetic_checks=checks,
                    numerical_matrices=matrices,min_fair_maps=best if matrices else None)
    try:
        # Beneficial flips cannot reduce repaired utility. If b fails, all
        # masks obtained by making its ownership less favorable also fail.
        for b in range(N):
            if not inc[b]:
                forbid([b])
            for j in bits(b^g):
                less = b^(1<<j)
                for i in range(3):
                    S.add_clause([-V(i,b),V(i,less)])
        # Prelearn two-mask conflicts using bitset intersections.
        for x in range(N):
            if inc[x]:
                for y in range(x):
                    if inc[y] and not inc[x]&inc[y]:
                        rankcores += forbid([x,y])
        # These maps all pass the zero matrix. Add further cuts only for
        # maps passing certified rational models of the currently chosen rows.
        addcuts(rng.sample(range(len(A)),120))
        zero = [0]*m
        rowbank.append((failure_set(zero),zero))
        while time.monotonic()<deadline:
            # Conflict-limited calls keep a Boolean timeout inconclusive.
            S.conf_budget(18000)
            sat = S.solve_limited()
            if sat is False:
                return "excluded",stats()
            if sat is None:
                continue
            models += 1
            pos = {k for k in S.get_model() if k>0}
            rows = []
            for i in range(3):
                F = {b for b in range(N) if V(i,b) in pos}
                high = [b for b in F if not any((b^(1<<j)) in F for j in bits(full^(b^g)))]
                rows.append(high)
            changed = False
            U = []
            for high in rows:
                req = sum(1<<b for b in high)
                old = next((r for f,r in rowbank if not req & ~f),None)
                if old is not None:
                    U.append(old)
                    continue
                support = everything
                for b in high:
                    support &= inc[b]
                if not support:
                    # Each new core is reusable in ALL rows, independently
                    # of every other row's utilities and its chosen rank.
                    for rep in range(7):
                        cand = high[:]
                        rng.shuffle(cand)
                        if rep==0:
                            cand.sort(key=lambda b:inc[b].bit_count())
                        core = []
                        left = everything
                        for b in cand:
                            v = left & inc[b]
                            if v!=left:
                                core.append(b)
                                left = v
                            if not left:
                                break
                        assert not left
                        for b in core[:]:
                            v = everything
                            for h in core:
                                if h!=b:
                                    v &= inc[h]
                            if not v:
                                core.remove(b)
                        rankcores += forbid(core)
                    changed = True
                    continue
                ms = max(1,min(900,int(1000*(deadline-time.monotonic()))))
                st,res = L.test(high,ms)
                checks += 1
                if st=="unsat":
                    lracores += forbid(res)
                    changed = True
                elif st=="sat":
                    f = failure_set(res)
                    assert not req & ~f
                    rowbank.append((f,res))
                    U.append(res)
                else:
                    # Do not learn a clause from an arithmetic timeout.
                    continue
            if changed:
                continue
            if len(U)!=3:
                return "arithmetic-timeout",stats()
            bad = [failure_set(r) for r in U]
            passes = [np.array([not ((f>>b)&1) for b in range(N)],bool) for f in bad]
            ids = np.flatnonzero(passes[0][A[:,0]] & passes[1][A[:,1]] & passes[2][A[:,2]]).tolist()
            assert cuts.isdisjoint(ids)
            matrices += 1
            best = min(best,len(ids))
            if not ids:
                counts = verify(U)
                assert counts[-1]==0
                print("COUNTEREXAMPLE U =",U,"independent prefix counts =",counts,flush=True)
                return "counterexample",stats()
            # Preserve row-label symmetry of the learned map set.
            addcuts(rng.sample(ids,min(180,len(ids))))
        return "budget",stats()
    finally:
        L.close()
        S.delete()

# Start with both whole sign classes whose diagonal cones resisted turn 5.
for ix,g in enumerate((488,295,247,95,183,123)):
    now = time.monotonic()
    if now>=end:
        break
    ans = run(g,min(end,now+(end-now)/(6-ix)))
    print("whole nine-item sign class",g,ans,"seconds",round(time.monotonic()-now,2),flush=True)
    if ans[0]=="counterexample":
        break
```
