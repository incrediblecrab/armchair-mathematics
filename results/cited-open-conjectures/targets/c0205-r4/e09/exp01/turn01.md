```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import json, tempfile, os

pc = int.bit_count

# A colored component is keyed by (number of rows, number of columns,
# sorted row masks minimized over permutations of its columns).
types = {(1, 0, (0,)): 1, (0, 1, ()): 1}
tree_counts = Counter({(1, 0): 1, (0, 1): 1})
for m in range(2, 8):
    for a in range(1, m):
        b = m-a
        if max(a, b) > 4:  # 2*max(a,b) <= m+L-1 <= 8
            continue
        relabel = [[sum(1 << p[j] for j in range(b) if s >> j & 1)
                    for s in range(1 << b)] for p in permutations(range(b))]
        for E in combinations(range(a*b), m-1):
            R, C = [0]*a, [0]*b
            for z in E:
                i, j = divmod(z, b)
                R[i] |= 1 << j
                C[j] |= 1 << i
            if 0 in R or 0 in C or m + sum(pc(v) == 1 for v in R+C) > 9:
                continue
            seen = 1
            while True:
                cols = 0
                for i in range(a):
                    if seen >> i & 1:
                        cols |= R[i]
                reach = 0
                for j in range(b):
                    if cols >> j & 1:
                        reach |= C[j]
                if reach == seen:
                    break
                seen = reach
            if pc(seen) != a:
                continue
            key = (a, b, min(tuple(sorted(p[v] for v in R)) for p in relabel))
            types[key] = types.get(key, 0) + 1
            tree_counts[a, b] += 1

@lru_cache(None)
def labeled(a, b, t):
    if t == 0:
        return int(a == b == 0)
    if a+b < t:
        return 0
    ans = 0
    for (i,j), count in tree_counts.items():
        if i > a or j > b or (a and not i) or (not a and not j):
            continue
        choices = comb(a-1,i-1)*comb(b,j) if a else comb(b-1,j-1)
        ans += choices*count*labeled(a-i,b-j,t-1)
    return ans

def assemble(F):
    H, shift = [], 0
    for a,b,R in F:
        H.extend(x << shift for x in R)
        shift += b
    T = [sum(1 << i for i,v in enumerate(H) if v >> j & 1) for j in range(7)]
    assert len(H) == shift == 7 and sum(map(pc,H)) == 11
    return H,T

def orders(F):
    return tuple(sorted((a+b for a,b,R in F), reverse=True))

def threepath(F):
    H,T = assemble(F)
    return orders(F) == (5,5,4) and max(map(pc,H+T)) == 2

forests = [F for F in combinations_with_replacement(sorted(types),3)
           if sum(x[0] for x in F) == sum(x[1] for x in F) == 7]
forests.sort(key=lambda F:(not threepath(F),orders(F),F))
def weight(F):
    aut = prod(factorial(a)*factorial(b)//types[a,b,R] for a,b,R in F)
    aut *= prod(factorial(t) for t in Counter(F).values())
    return factorial(7)**2//aut

total = sum(map(weight,forests))
assert total == labeled(7,7,3)
print("Covered color-preserving forest orbits / labeled forests:",len(forests),total)
print("Orbit counts by component orders:",sorted(Counter(map(orders,forests)).items()),flush=True)

# Exact single-block feasibility. Selected high rows may not hit the
# selected low columns (u matched, v unmatched). For any row subset T
# its demand must not exceed the sum of available capacities of columns.
# These are all the integral max-flow/min-cut conditions. At fixed
# selected/unselected counts only the largest row demands need checking.
@lru_cache(None)
def allowed(inside,outside):
    opts = []
    for u in range(5):
        for v in range(4):
            good = all(sum(inside[:i])+sum(outside[:j]) <=
                       u*min(4,j)+v*min(5,j)
                       +(4-u)*min(4,i+j)+(3-v)*min(5,i+j)
                       for i in range(len(inside)+1) for j in range(len(outside)+1))
            if good:
                opts.append((u,v))
    return tuple(opts)

def low_options(H):
    demand = [6-pc(x) for x in H]
    assert sum(demand) == 31
    return [allowed(*(tuple(sorted((demand[i] for i in range(7)
                                     if ((s >> i) & 1) == side),reverse=True))
                      for side in (1,0))) for s in range(128)]

def min_matched(opts):
    return [[min((u for u,v in o if u+v == t),default=8)
             for t in range(8)] for o in opts]

def analyze(H,T):
    outopt,inopt = low_options(H),low_options(T)
    mo,mi = min_matched(outopt),min_matched(inopt)
    E = [(i,j) for i in range(7) for j in range(7) if H[i] >> j & 1]
    cuts = {e:[] for e in E}
    for A in range(1,128):
        hi = [i for i in range(7) if A >> i & 1]
        once = twice = 0
        for i in hi:
            twice |= once & H[i]
            once |= H[i]
        for j in range(7):
            if not (once & ~twice) >> j & 1:
                continue
            i = next(i for i in hi if H[i] >> j & 1)
            free = 127 ^ once
            sub = free
            while True:
                B = sub | (1 << j)
                # U has high rows A and c low rows; V has high columns B
                # and d low columns. The sole U-to-V edge must be (i,j).
                spare = 11-len(hi)-pc(B)
                for c in range(max(0,spare-7),min(7,spare)+1):
                    d = spare-c
                    if mi[B][c]+mo[A][d] <= 4:
                        cuts[i,j].append((A,B,c,d))
                if not sub:
                    break
                sub = (sub-1)&free
    D = {e:{pc(A)+c for A,B,c,d in cc} for e,cc in cuts.items()}
    initial = [sorted(D[e]) for e in E]
    while all(D.values()):
        old = sum(map(len,D.values()))
        for i in range(7):
            es = [e for e in E if e[0] == i]
            if not es or not all(D[e] for e in es):
                continue
            cap = 8+len(es)
            mins = {e:11-max(D[e]) for e in es}
            for e in es:
                D[e] = {a for a in D[e] if 11-a+sum(mins.values())-mins[e] <= cap}
        for j in range(7):
            es = [e for e in E if e[1] == j]
            if not es or not all(D[e] for e in es):
                continue
            cap = 8+len(es)
            mins = {e:min(D[e]) for e in es}
            for e in es:
                D[e] = {a for a in D[e] if a+sum(mins.values())-mins[e] <= cap}
        if sum(map(len,D.values())) == old:
            break
    stage = "single-cut" if not all(initial) else "size-packing" if not all(D.values()) else "live"
    live = [[cut for cut in cuts[e] if pc(cut[0])+cut[2] in D[e]] for e in E] if stage=="live" else []
    return stage,E,initial,[sorted(D[e]) for e in E],live,outopt,inopt

directory = tempfile.mkdtemp(prefix="k4n14-expansion-")
manifest,stats,lstats = [],Counter(),Counter()
for idx,F in enumerate(forests):
    H,T = assemble(F)
    stage,E,initial,final,cuts,outopt,inopt = analyze(H,T)
    stats[stage] += 1
    lstats[stage] += weight(F)
    rec = dict(index=idx,components=F,weight=weight(F),H=H,E=E,
               stage=stage,initial=initial,final=final)
    if stage=="live":
        with open(os.path.join(directory,f"live{idx}.json"),"w") as f:
            json.dump(dict(cuts=cuts,outopt=outopt,inopt=inopt),f,separators=(",",":"))
    manifest.append(rec)
    if threepath(F):
        print("Three paths:",rec,flush=True)
with open(os.path.join(directory,"manifest.json"),"w") as f:
    json.dump(manifest,f,separators=(",",":"))
print("Stages (orbits, labeled):",[(s,stats[s],lstats[s]) for s in sorted(stats)])
print("Live indices and orders:",[(r["index"],orders(r["components"])) for r in manifest if r["stage"]=="live"])
print("Checkpoint:",directory,flush=True)
```
