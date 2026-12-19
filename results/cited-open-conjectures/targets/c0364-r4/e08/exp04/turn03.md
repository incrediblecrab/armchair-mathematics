```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from time import monotonic

# Unbounded A,B test for amplification of the hook factor. Work in the
# actual eight rows; rho[6:8] is identically zero because A,B have three rows.
start = monotonic()
def deficits(n):
    for c in combinations_with_replacement(range(n), 3):
        yield tuple(c.count(i) for i in range(n))

@lru_cache(maxsize=60000)
def hk(d, g, m):
    f = [1]+[0]*m
    for i, x in enumerate(d):
        lo = max(0, d[i-1]-g[i-1]) if i else 0
        hi = min(x,g[i]) if i < 7 else x
        if lo > hi:
            return 0
        f = [sum(f[s-j] for j in range(lo,min(s,hi)+1)) for s in range(m+1)]
    return f[m]-f[m-1]

def coll(a,b,c):
    u = [x-y for x,y in zip(b,a)]
    v = [x-y for x,y in zip(c,a)]
    i = next(i for i,x in enumerate(u) if x)
    return all(u[i]*y == v[i]*x for x,y in zip(u,v))

# Schubert inequalities for GL(6), generated from LR tableaux in rectangles.
def small_lr(a,b,t):
    if sum(a)+sum(b)!=sum(t) or any(x>y for x,y in zip(a,t)):
        return 0
    cells = [(i,j) for i in range(len(t)) for j in range(t[i],a[i],-1)]
    used=[0]*len(b)
    fill={}
    def rec(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for z in range(fill.get((i-1,j),-1)+1, min(len(b)-1,fill.get((i,j+1),len(b)-1))+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):
                continue
            fill[i,j]=z
            used[z]+=1
            ans+=rec(k+1)
            used[z]-=1
            del fill[i,j]
        return ans
    return rec(0)

def vec(I):
    # Coefficients in the three nonnegative gap variables of A or B.
    return tuple(sum(i<=j for i in I) for j in range(3))

facets={}
for k in range(1,6):
    subsets=list(combinations(range(6),k))
    parts={I:tuple(reversed([x-i for i,x in enumerate(I)])) for I in subsets}
    for K in subsets:
        raw={vec(I)+vec(J) for I in subsets for J in subsets
             if small_lr(parts[I],parts[J],parts[K])}
        facets[K]=[f for f in sorted(raw) if not any(
            h!=f and all(x<=y for x,y in zip(h,f)) for h in raw)]
Ks=sorted(facets)
print("GL6 proper subset bounds",len(Ks),"undominated linear forms",sum(map(len,facets.values())),flush=True)

lib=CDLL(find_library("z3"))
def fn(n, ret, *args):
    f=getattr(lib,"Z3_"+n)
    f.argtypes=args
    f.restype=ret
    return f
cfg=fn("mk_config",c_void_p)()
ctx=fn("mk_context",c_void_p,c_void_p)(cfg)
ev=fn("eval_smtlib2_string",c_char_p,c_void_p,c_char_p)
def smt(s):
    v=ev(ctx,s.encode()).decode().strip()
    if "error" in v:
        raise RuntimeError(v)
    return v
def plus(xs):
    xs=list(xs)
    return "(+ "+" ".join(xs)+")" if xs else "0"
def AND(xs):
    xs=list(xs)
    return "(and "+" ".join(xs)+")" if xs else "true"
def OR(xs):
    xs=list(xs)
    return "(or "+" ".join(xs)+")" if xs else "false"

ab=["a0","a1","a2","b0","b1","b2"]
gs=["g"+str(i) for i in range(6)]
ts=["t"+str(i) for i in range(6)]
ini=["(set-option :timeout 700)"]
for x in ab+gs+["tail"]:
    ini+=["(declare-const "+x+" Int)","(assert (>= "+x+" 0))"]
ini+=["(assert (>= a2 1))","(assert (>= b2 1))"]
for i,t in enumerate(ts):
    ini+=["(define-fun "+t+" () Int "+plus(gs[i:]+["tail"])+")"]
def lin(co,vs):
    return plus(x if v==1 else f"(* {v} {x})" for v,x in zip(co,vs) if v)
# size condition uses only the first six parts of rho
absize=lin((1,2,3)*2,ab)
ini+=["(define-fun sizeDiff () Int (- "+plus(ts)+" "+absize+"))"]
for k,K in enumerate(Ks):
    lhs=plus(ts[i] for i in K)
    for d in range(4):
        cond=AND(f"(<= (- {lhs} {lin(f,ab)}) {d})" for f in facets[K])
        ini+=[f"(define-fun p{k}_{d} () Bool {cond})"]
assert not smt("\n".join(ini))
D=list(deficits(8))
ss={d:tuple(sum(d[i] for i in K) for K in Ks) for d in D}
stats=Counter()
stail={}
sat_examples=[]
@lru_cache(maxsize=20000)
def positive_at_minimum(group,g):
    # Lowering any gap to its clipped value only adds tableau constraints.
    return tuple(d for d in D if d[6:]==group and
                 all(x-y<=z for x,y,z in zip(d,d[1:],g)) and hk(d,g,1)>0)

ended=False
for tail in [(0,0),(1,0),(2,0),(1,1),(3,0),(2,1)]:
    hit=Counter()
    group=[d for d in D if d[6:]==tail]
    for labs in combinations(group,3):
        if monotonic()-start>252:
            ended=True
            break
        if coll(*labs):
            continue
        mx=tuple(map(max,zip(*labs)))
        cen=tuple(map(sum,zip(*labs)))
        lower=tuple(map(min,(tuple(ss[d][i] for d in labs) for i in range(len(Ks)))))
        ranges=[range(max(0,*(d[i]-d[i+1] for d in labs)),mx[i]+1) for i in range(6)]
        for gg in product(*ranges):
            g=gg+(tail[0]-tail[1],)
            if any(hk(d,g,1)!=1 for d in labs):
                continue
            h=hk(cen,tuple(3*z for z in g),3)
            assert h>=1
            if h==1:
                continue
            hit["amplified"]+=1
            extra=[d for d in positive_at_minimum(tail,g) if d not in labs]
            blockers=[[k for k,(x,y) in enumerate(zip(ss[d],lower)) if x<y] for d in extra]
            if any(not ks for ks in blockers):
                hit["forced_subset"]+=1
                continue
            clauses=[f"(= tail {tail[0]})", f"(= sizeDiff {3-sum(tail)})"]
            clauses += [f"({'=' if v<mx[i] else '>='} g{i} {v})" for i,v in enumerate(gg)]
            clauses += [f"p{k}_{v}" for k,v in enumerate(lower)]
            clauses += [OR(f"(not p{k}_{ss[d][k]})" for k in ks) for d,ks in zip(extra,blockers)]
            result=smt("(push)\n(assert "+AND(clauses)+")\n(check-sat)")
            hit[result]+=1
            if result=="sat" and len(sat_examples)<5:
                model=smt("(get-value ("+" ".join(ab+ts)+"))").replace("\n"," ")
                sat_examples.append((labs,g,h,model))
            assert not smt("(pop)")
    stats.update(hit)
    print("tail",tail,"complete",not ended,dict(hit),"cumulative",dict(stats),
          "seconds",round(monotonic()-start,1),flush=True)
    if ended:
        break
print("SAT relaxations (not LR certificates):",sat_examples,flush=True)
```
