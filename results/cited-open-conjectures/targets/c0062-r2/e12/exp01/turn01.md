```python
from pathlib import Path
from tempfile import mkdtemp
from collections import Counter
from functools import cache
from itertools import product, accumulate
from math import factorial, prod, comb
import pickle, shutil, time

work = Path(mkdtemp(prefix="mac17-"))
start = time.monotonic()

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

P = [parts(n, n) for n in range(18)]
@cache
def hooks(p):
    return tuple((r-j, sum(s >= j for s in p[i+1:]))
                 for i,r in enumerate(p) for j in range(1,r+1))

@cache
def pref(p):
    return tuple(accumulate(p + (0,)*(17-len(p))))

def dominates(p, u):
    return all(x >= y for x,y in zip(pref(p), pref(u)))

def complement(p, w, N):
    return tuple(v for a in reversed(p + (0,)*(N-len(p))) if (v := w-a))

@cache
def strips(p, a):
    result = []
    for z in product(*(range(v, p[i+1]-1 if i+1<len(p) else -1, -1)
                       for i,v in enumerate(p))):
        if sum(z) != sum(p)-a:
            continue
        u = tuple(x for x in z if x)
        cols = {j for x,y in zip(p,z) for j in range(y+1,x+1)}
        mult = Counter(u)
        hl = tuple(mult[j] for j in mult if j not in cols and j+1 in cols)
        result.append((u, hl))
    return tuple(result)

strict, remaining, stats = [], [], Counter()
for p in P[17]:
    for u in P[17]:
        if not dominates(p,u):
            continue
        stats["dominated"] += 1
        if len(p) == len(u):
            stats["equal_length"] += 1
        elif any(x == y for x,y in zip(pref(p)[:len(u)-1],pref(u))):
            stats["proper_prefix_equality_after_length"] += 1
        else:
            strict.append((p,u))
            if u[0] == 1:
                stats["strict_column_target"] += 1
                continue
            star = complement(p,p[0],len(u))
            # To infer this entry from the smaller complement, h(p)/h(star)
            # must be positive. Match factors by (arm,leg); discard [1]_t.
            hp, hs = Counter(hooks(p)), Counter(hooks(star))
            hp.pop((0,0),None); hs.pop((0,0),None)
            if sum(star)<17 and not (hs-hp):
                stats["strict_smaller_hook_contained_complement"] += 1
                continue
            remaining.append((p,u))

# Compute E[p,v]=[s_v]P_p(t) exactly, to bound all coefficients of D
# before using any word-sized arithmetic in the main calculation.
def add(x,y,sign=1,shift=0):
    if len(x)<len(y)+shift:
        x.extend([0]*(len(y)+shift-len(x)))
    for i,c in enumerate(y,shift):
        x[i] += sign*c

E = {(): {(): (1,)}}
parents = {}
maxbound, boundarg = 0,None
sizes = {}
for n in range(1,18):
    parents[n] = {}
    for g in P[n]:
        for a in range(1,g[0]+1):
            for eta,hl in strips(g,a):
                parents[n].setdefault((a,eta),[]).append((g,hl))
    for p in P[n]:
        row = {}
        for u in P[n]:
            if not dominates(p,u):
                continue
            a, eta = u[0],u[1:]
            v = []
            for tau,hl in strips(p,a):
                w = E[tau].get(eta)
                if w is None:
                    continue
                w = list(w)
                for j in hl:
                    add(w,w.copy(),-1,j)
                add(v,w)
            for g,_ in parents[n][a,eta]:
                if g != u and g in row:
                    add(v,row[g],-1)
            while v and not v[-1]:
                v.pop()
            if v:
                row[u] = tuple(v)
        assert row[p] == (1,)
        E[p] = row
        # H_{v,p}(q,t) is coefficientwise nonnegative and H_{v,p}(1,1)=f^v.
        # Consequently ||D_{p,lambda}||_1 <= sum_v ||E[p,v]||_1 f^v.
        bound = sum(sum(map(abs,w)) * (factorial(n)//prod(a+l+1 for a,l in hooks(v)))
                    for v,w in row.items())
        if bound>maxbound:
            maxbound,boundarg=bound,p
    sizes[n] = sum(len(E[p]) for p in P[n])

assert E[(3,)][(2,1)] == (0,-1)
assert E[(3,)][(1,1,1)] == (0,0,1)
with (work/"pre.pkl").open("xb") as f:
    pickle.dump((P,strict,remaining,parents,E,maxbound),f,protocol=5)
print("workspace",work,"C++",shutil.which("g++") or shutil.which("clang++"))
print("p(17)",len(P[17]),"strict",len(strict),"remaining",len(remaining),dict(stats))
print("exact global coefficient-height bound for D:",maxbound,"bits",maxbound.bit_length(),"at",boundarg)
print("nonzero inverse Kostka entries in size 17:",sizes[17],"seconds",round(time.monotonic()-start,2))
```
