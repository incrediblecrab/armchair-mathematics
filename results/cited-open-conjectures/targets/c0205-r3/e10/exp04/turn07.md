```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# The two remaining nonuniform profiles in the order-14 research-log list:
# q=4, h=12, m=50, with (a,b)=(6,8) or (7,7).
n, F = 14, 16383
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def mask(g): return sum(1 << x for x in g)
def zone(x): return int(x >= 5) + int(x >= 8)

def tasks(s,a):
    l = 5-s
    p = tuple([*range(l), *range(5,5+s), *range(l,5), *range(8,11-s),
               *range(5+s,8), *range(11-s,14)])
    groups = {}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c)),[]).append(i)
    for ns in product(*(range(1+len(g)) for g in groups.values())):
        if sum(ns) != a: continue
        w = 1
        if a == 7:
            d = dict(zip(groups,ns))
            rev = tuple(len(g)-d[y,x] for (x,y),g in groups.items())
            if rev < ns: continue
            w += int(ns != rev)
        yield s,mask(i for g,h in zip(groups.values(),ns) for i in g[:h]),p,w

def formula(A,p):
    B = F ^ A
    pool = IDPool()
    f = []
    def card(es,lo,hi):
        if len(es)<lo or hi<lo: f.append([]); return
        if lo: f.extend(CardEnc.atleast(es,bound=lo,vpool=pool).clauses)
        if hi<len(es):
            f.extend(CardEnc.atmost(es,bound=hi,vpool=pool,encoding=(
                EncType.pairwise if hi==1 else EncType.seqcounter)).clauses)
    ed = {(x,y):pool.id(('e',x,y)) for x in range(n) for y in range(n)
          if x!=y and abs(zone(x)-zone(p[y]))<=1}
    ll = {e:z for e,z in ed.items() if A>>e[0]&B>>e[1]&1}
    hh = {e:[] for e in ed if B>>e[0]&A>>e[1]&1}
    card(list(ll.values()),4,4)
    card([ed[e] for e in hh],12,12)
    match = {e:pool.id() for e in ll}
    card(list(match.values()),3,3)
    for e,z in match.items(): f.append([-z,ll[e]])
    for i in range(n):
        for h,low in ((0,A),(1,B)):
            d = 3 if low>>i&1 else 4
            hi = d if d==3 else d+50-(42+n-low.bit_count())
            card([v for e,v in ed.items() if e[h]==i],d,hi)
            card([v for e,v in match.items() if e[h]==i],0,1)

    # Every bipartite heavy 4-cycle is forbidden by the forest theorem.
    for x,u in combinations(bits(B),2):
        js = [y for y in bits(A) if (x,y) in hh and (u,y) in hh]
        for y,v in combinations(js,2):
            f.append([-ed[x,y],-ed[x,v],-ed[u,y],-ed[u,v]])

    groups = {}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c),A>>i&1),[]).append(i)
    order = sorted(ed,key=lambda e:(0 if e in ll else 1 if e in hh else 2,e))
    for g in groups.values():
        for u,v in zip(g,g[1:]):
            def sw(x): return v if x==u else u if x==v else x
            chain = 0
            for i,j in order:
                x,y = ed[i,j],ed[sw(i),sw(j)]
                if x==y: continue
                pre = [-chain] if chain else []
                f.append(pre+[-x,y])
                z = pool.id()
                f.extend((pre+[-x,-y,z],pre+[x,y,z]))
                chain = z

    for dual in (False,True):
        E = {(y,x) if dual else (x,y):z for (x,y),z in ed.items()}
        LA,LB = (B,A) if dual else (A,B)
        out = [mask(j for j in range(n) if (i,j) in E) for i in range(n)]
        inc = [mask(i for i in range(n) if (i,j) in E) for j in range(n)]
        hits = {}
        def hit(I,c):
            k = I,c
            if k not in hits:
                es = [E[x,c] for x in bits(I&inc[c])]
                if len(es)<2: z = es[0] if es else 0
                else:
                    z = pool.id()
                    f.extend([[-v,z] for v in es])
                    f.append([-z]+es)
                hits[k] = z
            return hits[k]
        def duplicate(es):
            z = pool.id()
            for u,v in combinations(es,2): f.append([-u,-v,z])
            return z
        dr = {x:duplicate([E[x,y] for y in bits(LB&out[x])]) for x in bits(LA)}
        dc = {y:duplicate([E[x,y] for x in bits(LA&inc[y])]) for y in bits(LB)}
        for side in range(3):
            g = [i for i in range(n) if zone(p[i] if dual else i)==side]
            for size in range(2,len(g)+1):
                for ii in combinations(g,size):
                    I = mask(ii)
                    if not I & LB: continue
                    elig = set()
                    for ss in combinations(bits(F^I),2):
                        S = mask(ss)
                        W = F^I^S
                        if not W&LA: continue
                        if any(not inc[c]&I or not out[c]&W for c in ss): continue
                        mixed = bool(I&LA and W&LB)
                        if mixed and any(
                            (not (inc[c]&I&LA)) if LA>>c&1 else (not (out[c]&W&LB))
                            for c in ss): continue
                        # Minima for each of the four arc classes, charged
                        # separately on rows in I and columns in W. Only the
                        # unique heavy crossing can be counted on both shores.
                        req = [0]*4
                        rowshort = colshort = -1
                        for x in ii:
                            low = bool(LA>>x&1)
                            m = out[x] & ~W
                            d = 3 if low else 4
                            if m.bit_count()<d:
                                if low or m.bit_count()!=3 or rowshort>=0: break
                                rowshort = x
                            # The missing crossing could increase the number
                            # of available high columns by one in a high row.
                            o = 0 if low else 2
                            req[o] += max(0,d-(m&LA).bit_count()-int(not low))
                            req[o+1] += max(0,d-(m&LB).bit_count())
                        else:
                            for y in bits(W):
                                low = bool(LB>>y&1)
                                m = inc[y] & ~I
                                d = 3 if low else 4
                                if m.bit_count()<d:
                                    if low or m.bit_count()!=3 or colshort>=0: break
                                    colshort = y
                                o = 0 if low else 1
                                req[o] += max(0,d-(m&LB).bit_count()-int(not low))
                                req[o+2] += max(0,d-(m&LA).bit_count())
                            else:
                                limits = (4,3*LA.bit_count()-4,3*LB.bit_count()-4,13)
                                if any(x>y for x,y in zip(req,limits)): continue
                                for x in bits(I&LB if rowshort<0 else 1<<rowshort):
                                    js = W&LA&out[x]
                                    if colshort>=0: js &= 1<<colshort
                                    elig.update((x,y) for y in bits(js))
                    if not elig: continue
                    zs = [z for c in bits(F^I) if (z:=hit(I,c))]
                    card(zs,3,len(zs))
                    gate = pool.id()
                    if len(zs)>3:
                        f.extend([[-gate]+cl for cl in
                                  CardEnc.atmost(zs,bound=3,vpool=pool).clauses])
                    # In a mixed heavy cut at q=4, ALL four low-low arcs
                    # are spent: those from I intersect LA have distinct
                    # targets; the others go into W intersect LB and have
                    # distinct sources. Every separator vertex in LA must
                    # be reached by I intersect LA.
                    if I&LA and (LB&~I).bit_count()>2:
                        for x in bits(LA&~I): f.append([-gate,-dr[x]])
                        for y in bits(LB):
                            ext = hit(LA&~I,y)
                            if I>>y&1:
                                f.append([-gate,-dc[y]])
                                if ext: f.append([-gate,-ext])
                            elif (z:=hit(I,y)):
                                f.append([-gate,-z,-dc[y]])
                                if ext: f.append([-gate,-z,-ext])
                        diffs = []
                        for c in bits(LA&~I):
                            z = hit(I,c)
                            if not z: continue
                            v = hit(I&LA,c)
                            if v==z: continue
                            if v:
                                diff = pool.id()
                                f.append([-z,v,diff])
                            else: diff = z
                            diffs.append(diff)
                        for u,v in combinations(diffs,2): f.append([-gate,-u,-v])
                    for x,y in sorted(elig):
                        z = hit(I^(1<<x),y)
                        w = gate
                        if z:
                            w = pool.id()
                            f.extend(([-w,gate],[-w,-z]))
                        hh[(y,x) if dual else (x,y)].append(w)
    for e,ws in hh.items(): f.append([-ed[e]]+ws)
    return f,ed

def verify(ed,pos,p):
    a = [1<<i for i in range(n)]
    for (x,y),v in ed.items():
        if v in pos: a[x] |= 1<<y
    unions = [0]*(1<<n)
    fail,cert = [],{}
    for I in range(1,1<<n):
        b = I&-I
        H = unions[I] = unions[I^b]|a[b.bit_length()-1]
        if I.bit_count()>11: continue
        d = H.bit_count()-I.bit_count()
        if d<3: fail.append((I,H))
        if d==3:
            for x in bits(I):
                for y in bits(a[x]&~unions[I^(1<<x)]&~I):
                    cert.setdefault((x,p[y]),I)
    if not fail:
        assert len(cert)==50
        for i in range(n):
            assert not (a[i].bit_count()==4 and sum(m>>i&1 for m in a)==4)
        print("HIT k=3 matrix",tuple(mask(p[j] for j in bits(m)) for m in a),
              "matching",p,"cert (row,column):tight-row-mask",sorted(cert.items()),flush=True)
        raise SystemExit
    return fail

def trial(t,budget):
    s,A,p,w = t
    f,ed = formula(A,p)
    with Solver(name='cadical195',bootstrap_with=f) as sol:
        while True:
            sol.conf_budget(budget)
            ok = sol.solve_limited()
            if ok is not True: return ok
            for I,H in verify(ed,set(sol.get_model()),p):
                sol.add_clause([z for (x,y),z in ed.items() if I>>x&1 and not H>>y&1])

start = monotonic()
todo = sorted([t for a in (6,7) for s in (1,2) for t in tasks(s,a)],
              key=lambda t:(t[1],t[0]))
stats = Counter()
print("q=4,h=12 layout totals (a,split)", dict(Counter(
    (A.bit_count(),s) for s,A,p,w in todo for _ in range(w))),flush=True)
for budget in (2500,12000,50000,180000):
    pend = []
    for j,t in enumerate(todo):
        if monotonic()-start>258:
            pend.extend(todo[j:])
            break
        s,A,p,w = t
        if trial(t,budget) is False: stats[A.bit_count(),s] += w
        else: pend.append(t)
    todo = pend
    print("budget",budget,"UNSAT weighted (a,split)",dict(stats),
          "outstanding reps",len(todo),"seconds",round(monotonic()-start,1),flush=True)
    if not todo or monotonic()-start>258: break
if len(todo)<100: print("remaining (s,A)",[(s,A) for s,A,p,w in todo],flush=True)
```
