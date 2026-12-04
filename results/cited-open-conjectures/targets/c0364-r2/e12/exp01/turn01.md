```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import re
import numpy as np

def schubert(I):
    return tuple(i - t for t, i in reversed(list(enumerate(I))))

def rigid(a, b, c):
    if sum(a) + sum(b) != sum(c) or any(x > z for x, z in zip(a, c)):
        return False
    cells = [(i, j) for i in range(len(a)) for j in range(c[i]-1, a[i]-1, -1)]
    used = [0]*len(b)
    tab = {}
    def visit(t):
        if t == len(cells):
            return 1
        i, j = cells[t]
        lo = tab.get((i-1, j), -1) + 1
        hi = tab.get((i, j+1), len(b)-1)
        n = 0
        for v in range(lo, hi+1):
            if used[v] == b[v] or (v and used[v] == used[v-1]):
                continue
            tab[i,j] = v
            used[v] += 1
            n += visit(t+1)
            used[v] -= 1
            del tab[i,j]
            if n >= 2:
                break
        return n
    return visit(0) == 1

seeds = []
for k, u, v in [(5, 2, 1), (6, 0, 2)]:
    for S in combinations(range(8), k):
        a = tuple(sum(s > i for s in S) for i in range(8))
        g = tuple(sum(s >= i for s in S) for i in range(8))
        seeds.append((S, a + (u,v) + g))
X = np.array([s[1] for s in seeds], dtype=np.int32)

def lr3(l, m, n):
    if any(x > y for x,y in zip(l,n)) or sum(n)-sum(l) != sum(m):
        return 0
    @lru_cache(None)
    def row(i, b1, b2, b3, prev1, prev2):
        if i == 8:
            return int((b1,b2,b3) == tuple(m))
        d = n[i]-l[i]
        total = 0
        for t3 in range(min(d, m[2]-b3, b2-b3)+1):
            if i and n[i] > l[i-1]+prev1+prev2:
                continue
            for t2 in range(max(0,d-t3-(m[0]-b1)),
                            min(d-t3,m[1]-b2,b1-b2)+1):
                t1 = d-t3-t2
                if i and (l[i]+t1 > l[i-1] or l[i]+t1+t2 > l[i-1]+prev1):
                    continue
                total += row(i+1,b1+t1,b2+t2,b3+t3,t1,t2)
        return total
    return row(0,0,0,0,0,0)

print("placements by (size, exact LR count):",
      Counter((len(S),lr3(x[:8],(x[8]+x[9],x[9],x[9]),x[10:])) for S,x in seeds),
      flush=True)

allforms, keep, byrank = [], [], []
for r in range(1,8):
    subsets = list(combinations(range(8),r))
    part = {I:schubert(I) for I in subsets}
    sizes = {I:sum(part[I]) for I in subsets}
    bysize = {}
    for K in subsets:
        bysize.setdefault(sizes[K],[]).append(K)
    groups = {}
    start = len(allforms)
    for I in subsets:
        for J in subsets:
            for K in bysize.get(sizes[I]+sizes[J],()):
                if not rigid(part[I],part[J],part[K]):
                    continue
                A, B = int(0 in J), sum(j < 3 for j in J)
                h = tuple(int(i in I) for i in range(8)) + (A,B) + tuple(-int(i in K) for i in range(8))
                key = tuple(sum(i <= t for i in I) for t in range(7)) + (A,B) + tuple(-sum(k <= t for k in K) for t in range(7))
                groups.setdefault(key,len(allforms))
                allforms.append((I,J,K,h))
    # For equal rank, these coordinates multiply the nonnegative partition
    # gaps, plus a common determinant term. Domination applies to remainders too.
    keys = list(groups)
    masks = []
    for col in zip(*keys):
        exact = {}
        for j,t in enumerate(col):
            exact[t] = exact.get(t,0) | (1 << j)
        acc = 0
        for t in sorted(exact):
            acc |= exact[t]
            exact[t] = acc
        masks.append(exact)
    nr = 0
    for j,key in enumerate(keys):
        d = (1 << len(keys))-1
        for mask,t in zip(masks,key):
            d &= mask[t]
        if d == 1 << j:
            keep.append(groups[key])
            nr += 1
    byrank.append((r,len(allforms)-start,len(keys),nr))

Hfull = np.array([z[3] for z in allforms],dtype=np.int32)
Hallseed = Hfull @ X.T
assert len(allforms) == 8499 and Hallseed.min() >= 0
H = Hfull[keep]
V = Hallseed[keep]
print("(rank, rigid, distinct, undominated):",byrank)
for j0,j1 in [(0,56),(56,84)]:
    print("seed size",len(seeds[j0][0]),"first placement maximum",int(Hallseed[:,j0].max()),
          "histogram of indexed maxima over individual placements",
          sorted(Counter(map(int,Hallseed[:,j0:j1].max(axis=0))).items()))
print("native exact solver:",find_library("z3"),flush=True)

names = [f"l{i}" for i in range(8)]+["p","q"]+[f"n{i}" for i in range(8)]
def lin(coeff):
    terms = [v if a == 1 else f"(- {v})" if a == -1 else f"(* {int(a)} {v})"
             for a,v in zip(coeff,names) if a]
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ "+" ".join(terms)+")"
trace = np.array([1]*8+[1,3]+[-1]*8)
base = [f"(declare-const {v} Int)" for v in names]
base += ["(assert (= l7 0))","(assert (>= n7 0))",f"(assert (= {lin(trace)} 0))"]
for v in ["l","n"]:
    base.extend(f"(assert (> {v}{i} {v}{i+1}))" for i in range(7))
for j,h in enumerate(H):
    hh = h if sum(h[:8]) <= 4 else h-trace
    base += [f"(define-fun h{j} () Int {lin(hh)})",f"(assert (>= h{j} 2))"]

def native_solve(text,ms):
    lib = C.CDLL(find_library("z3"))
    P, S, U = C.c_void_p, C.c_char_p, C.c_uint
    def fn(name,out,*args):
        f = getattr(lib,"Z3_"+name)
        f.restype, f.argtypes = out,list(args)
        return f
    cfg = fn("mk_config",P)()
    fn("set_param_value",None,P,S,S)(cfg,b"timeout",str(ms).encode())
    ctx = fn("mk_context",P,P)(cfg)
    fn("del_config",None,P)(cfg)
    try:
        sol = fn("mk_solver",P,P)(ctx)
        fn("solver_inc_ref",None,P,P)(ctx,sol)
        fn("solver_from_string",None,P,P,S)(ctx,sol,text.encode())
        res = fn("solver_check",C.c_int,P,P)(ctx,sol)
        if res == -1:
            return "UNSAT",None
        if res == 0:
            return fn("solver_get_reason_unknown",S,P,P)(ctx,sol).decode(),None
        model = fn("solver_get_model",P,P,P)(ctx,sol)
        s = fn("model_to_string",S,P,P)(ctx,model).decode()
        val = dict(re.findall(r"(?m)^\s*(l[0-7]|n[0-7]|p|q)\s*->\s*(\d+)\s*$",s))
        if not all(v in val for v in names):
            return "SAT (raw model)",s[:2500]
        return "SAT",[int(val[v]) for v in names]
    finally:
        fn("del_context",None,P)(ctx)

for label,reg,inds in [
    ("q=1",["(= q 1)","(>= p 2)"],range(56)),
    ("p=1, q>=2",["(= p 1)","(>= q 2)"],range(56,84)),
    ("p>=2, q>=2",["(>= p 2)","(>= q 2)"],range(84))]:
    clauses = []
    for s in inds:
        js = np.flatnonzero(V[:,s] >= 3)
        atoms = [f"(<= h{j} {int(V[j,s])-1})" for j in js]
        clauses.append("(assert "+("(or "+" ".join(atoms)+")" if atoms else "false")+")")
    print(label,"blocker-clause lengths",min(map(len,clauses)),max(map(len,clauses)),flush=True)
    if not find_library("z3"):
        continue
    text = "\n".join(base + [f"(assert {t})" for t in reg] + sorted(set(clauses),key=len))
    status,x = native_solve(text,45000)
    print(label,status,flush=True)
    if status != "SAT":
        if x is not None:
            print(x)
        continue
    l,p,q,n = tuple(x[:8]),x[8],x[9],tuple(x[10:])
    target = Hfull @ np.array(x,dtype=np.int64)
    fit = [s for s,(_,a) in enumerate(seeds) if p >= a[8] and q >= a[9]]
    margins = (target[:,None]-Hallseed[:,fit]).min(axis=0)
    assert int(trace @ x)==0 and 2 <= target.min() <= 20 and margins.max() < 0
    print("verified survivor",l,(p+q,q,q),n,"min Horn",int(target.min()),
          "best remainder min",int(margins.max()),flush=True)
    print("exact base LR",lr3(l,(p+q,q,q),n),flush=True)
```
