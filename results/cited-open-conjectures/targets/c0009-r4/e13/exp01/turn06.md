```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Project one end to width 14. Any identity red P9 here extends to a
# reflected P10: its smallest vertex has >=14 red neighbors, at most 13
# of them at or before the largest vertex of the path.
W = 14
ends = list(combinations(range(5), 2))
es = list(combinations(range(W), 2))
masks = [m for m in range(1024) if m.bit_count() <= 4]
S = Solver(name="g4")
top = 0

def new():
    global top
    top += 1
    return top

def add(*q):
    S.add_clause(q)

X = {e:new() for e in es}
def edge(i,j):
    return X[min(i,j),max(i,j)]

def gate(a,b,is_or):
    if a is None:
        return b if is_or else None
    if b is None:
        return a if is_or else None
    q = new()
    if is_or:
        add(-q,a,b); add(q,-a); add(q,-b)
    else:
        add(-q,a); add(-q,b); add(q,-a,-b)
    return q

def total(A,cap):
    if len(A)<2:
        return A
    m = len(A)//2
    a,b = total(A[:m],cap),total(A[m:],cap)
    c = [new() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(c)-i)+1):
            t = i+j
            if t:
                add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),c[t-1])
            if t<len(c):
                add(*([a[i]] if i<len(a) else []),*([b[j]] if j<len(b) else []),-c[t])
    return c

delta = [[new() for _ in range(8)] for _ in range(W)]
for row in delta:
    for a,b in zip(row,row[1:]):
        add(-b,a)
D = total(sum(delta,[]),9)

for k in (9,10):
    for sub in combinations(range(W),k):
        for rev in range(1+(k==10)):
            t = list(sub)
            p = [t.pop(-1 if (j+rev)%2 else 0) for j in range(k)]
            add(*(edge(a,b) for a,b in zip(p,p[1:])))
for p in combinations(range(W),5):
    add(*(-edge(a,b) for a,b in zip(p,p[1:]+p[:1])))

for i,j in es:
    mid = list(range(i+1,j))
    if not mid:
        continue
    ext = [z for z in range(W) if z<i or z>j]
    # Internal degrees plus deficits, subtracting known complementary
    # common neighbors (an OR replaces the two incidences there).
    terms = [edge(i,j)]*2 + delta[i]+delta[j]
    for v in mid:
        terms += [edge(i,v),edge(j,v)]
    for z in ext:
        terms.append(gate(edge(i,z),edge(j,z),True))
    U = total(terms,W+10)
    p2,p3 = new(),new()
    for v in mid:
        add(-edge(i,v),-edge(v,j),p2)
    for v,w in combinations(mid,2):
        add(-edge(i,v),-edge(v,w),-edge(w,j),p3)
    add(-p2,U[W])
    add(-p3,U[W+9])
    for z in ext:
        add(-p3,-edge(i,z),-edge(j,z))
    for z,w in combinations(ext,2):
        add(-p2,-edge(i,z),-edge(j,z),-edge(i,w),-edge(j,w),-edge(z,w))

# O: peel farthest, I: peel nearest. Inner steps build a suffix of the
# forbidden path and outer steps build a prefix; the two parities advance
# independently. Each schedule has exactly s empty slots on an avoider.
words = ["OOOOOOOO","IIIIIIII","OOOOIIII","IIIIOOOO",
         "OIOIOIOI","IOIOIOIO","OOIIOOII","IIOOIIOO"]
keys = [(w,o) for w in words for o in (0,1)]
H = {}
def simulate(word,ori,mask=None):
    symbolic = mask is None
    if symbolic:
        live = {e:-x for e,x in X.items()}
    else:
        blue = {e for k,e in enumerate(ends) if mask>>k&1}
        live = {e:True for e in es if e not in blue}
    holes = []
    cost = 0
    lo,span = 0,1
    no=ni=0
    for how in word:
        inner = how=="I"
        col = ((ni&1)^ori) if inner else (1^(no&1)^ori)
        low = bool(col)^inner
        nxt = {}
        if not inner and not col:
            # Farthest row may remove an edge beyond the prefix. Let it
            # always do so; this enlarges the surviving prefix, hence can
            # only UNDERESTIMATE holes in subsequent column slots.
            nxt = live
        else:
            for v in range(lo+span if col else lo,W):
                group = ([(u,v) for u in range(lo,v-span+1)] if col else
                         [(v,u) for u in range(v+span,W)])
                if not low:
                    group.reverse()
                seen = None
                for e in group:
                    q = live.get(e)
                    if q is None:
                        continue
                    if seen is not None:
                        nxt[e] = gate(q,seen,False) if symbolic else True
                    seen = gate(q,seen,True) if symbolic else True
                if col:
                    if seen is None:
                        cost += 1
                    elif symbolic:
                        holes.append(-seen)
        live = nxt
        if inner:
            ni += 1; span += 1
        else:
            no += 1
            if col: lo += 1
    if symbolic:
        assert cost==0
        return total(holes,5)
    return cost

for key in keys:
    H[key] = simulate(*key)
base = {m:tuple(simulate(w,1-o,m) for w,o in keys) for m in masks}

@lru_cache(None)
def md(m):
    B = {e for k,e in enumerate(ends) if m>>k&1}
    deg = [sum(i in e for e in B) for i in range(5)]
    req = []
    for i,j in ends:
        inside = range(i+1,j)
        short = any((i,v) in B and (v,j) in B for v in inside)
        long = any((i,v) in B and (v,w) in B and (w,j) in B
                   for v,w in combinations(inside,2))
        if not (short or long): continue
        outside = [z for z in range(5) if (z<i or z>j) and
                   tuple(sorted((i,z))) in B and tuple(sorted((j,z))) in B]
        if (long and outside) or any(e in B for e in combinations(outside,2)):
            return 9
        req.append((i,j,15-deg[i]-deg[j]-(0 if long else 9-len(outside))))
    @lru_cache(None)
    def search(d):
        gap,i,j = max(((k-d[i]-d[j],i,j) for i,j,k in req),default=(0,0,0))
        cost = sum(d)
        if gap<=0: return cost
        if cost+gap>8: return 9
        best = 9
        for a in range(gap+1):
            t = list(d); t[i]+=a; t[j]+=gap-a
            best=min(best,search(tuple(t)))
            if best==cost+gap: break
        return best
    return search((0,)*5)

cache = {}
def test(s,m,other):
    budget = 8-2*s-md(other)
    limits = tuple(s-v for v in base[other])
    key = m,budget,limits
    if key in cache: return cache[key]
    if min(limits)<0 or budget<0: return False
    asm = [-D[budget]] + [X[e] if m>>k&1 else -X[e] for k,e in enumerate(ends)]
    asm += [-H[key2][cap] for key2,cap in zip(keys,limits)]
    S.conf_budget(350)
    result = S.solve_limited(assumptions=asm)
    cache[key] = result
    return result

print("width,variables,clauses:",W,top,S.nof_clauses(),flush=True)
start=monotonic()
for s,h in [(0,0),(1,1),(2,2),(3,3),(4,4),
            (1,0),(2,1),(2,0),(3,2),(3,1),(3,0),(4,3),(4,2),(4,1),(4,0)]:
    P = [(l,r) for l in masks for r in masks if l<=r and
         l.bit_count()+r.bit_count()==h]
    P.sort(key=lambda p:(-max(md(p[0]),md(p[1])),-max(x.bit_count() for x in p),p))
    cnt = Counter()
    excluded = []
    for l,r in P:
        if monotonic()-start>247:
            print("PARTIAL",s,h,len(P),dict(cnt),"tested; examples",excluded[:15],flush=True)
            raise SystemExit
        if md(l)+md(r)>8-2*s:
            cnt["width5-excluded"]+=1
            continue
        a=test(s,r,l)
        b=True if a is False else test(s,l,r)
        if a is False or b is False:
            cnt["width14-excluded-after-width5"]+=1
            excluded.append((l,r))
        elif a is None or b is None:
            cnt["budget-unknown"]+=1
        else:
            cnt["both-local-projections-SAT"]+=1
    print(s,h,len(P),dict(cnt),"examples",excluded[:15],flush=True)
```
