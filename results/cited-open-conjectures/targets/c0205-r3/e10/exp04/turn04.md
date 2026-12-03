```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer

n, F = 14, (1 << 14)-1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it): return sum(1 << x for x in it)
def zone(x): return int(x >= 5) + int(x >= 8)

def layouts(s):
    l = 5-s
    p = tuple([*range(l), *range(5,5+s), *range(l,5), *range(8,11-s),
               *range(5+s,8), *range(11-s,14)])
    groups = {}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c)),[]).append(i)
    for ns in product(*(range(1+len(g)) for g in groups.values())):
        if sum(ns) != 7: continue
        d = dict(zip(groups,ns))
        rev = tuple(len(g)-d[y,x] for (x,y),g in groups.items())
        if ns <= rev:
            L = mask(x for g,h in zip(groups.values(),ns) for x in g[:h])
            yield (s,L,p,1+int(ns!=rev))

def build(L,p):
    B = F^L
    pool = IDPool()
    f = []
    def card(xs,lo,hi):
        if len(xs)<lo: f.append([]); return
        if lo:
            f.extend(CardEnc.atleast(xs,bound=lo,vpool=pool).clauses)
        if hi<len(xs):
            f.extend(CardEnc.atmost(xs,bound=hi,vpool=pool,encoding=(
                EncType.pairwise if hi==1 else EncType.seqcounter)).clauses)
    E = {(x,y):pool.id(('e',x,y)) for x in range(n) for y in range(n)
         if x!=y and abs(zone(x)-zone(p[y]))<=1}
    for x in range(n):
        low = L>>x&1
        card([z for (i,j),z in E.items() if i==x],4-low,4-low)
        card([z for (i,j),z in E.items() if j==x],3+low,3+low)
    ll = {(i,j):z for (i,j),z in E.items() if (L>>i&B>>j)&1}
    card(list(ll.values()),3,3)
    for x in range(n):
        for h in (0,1): card([z for e,z in ll.items() if e[h]==x],0,1)
    heavy = {e:[] for e in E if (B>>e[0]&L>>e[1])&1}
    # Vertices of identical type may be sorted by their number of heavy
    # incident arcs. This degree is invariant under relabeling the others.
    groups = {}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c),L>>i&1),[]).append(i)
    for g in groups.values():
        if len(g)<2: continue
        prev = None
        for x in g:
            h = L>>x&1
            es = [E[e] for e in heavy if e[h]==x]
            deg = []
            for j in range(1,min(4,len(es))+1):
                z = pool.id()
                f.extend([[-z]+cl for cl in CardEnc.atleast(es,bound=j,vpool=pool).clauses])
                f.extend([[z]+cl for cl in CardEnc.atmost(es,bound=j-1,vpool=pool).clauses])
                deg.append(z)
            if prev is not None:
                for j,z in enumerate(deg):
                    f.append([-z]+(prev[j:j+1]))
            prev=deg

    # q=3 forces U subset B or W subset A for every critical heavy arc.
    for dual in (False,True):
        T = {(j,i) if dual else (i,j):z for (i,j),z in E.items()}
        G = L if dual else B
        H = F^G
        g = tuple(bits(G))
        out = [mask(j for j in range(n) if (x,j) in T) for x in range(n)]
        inc = [mask(x for x in range(n) if (x,j) in T) for j in range(n)]
        hits = {}
        def hit(I,c):
            key = I,c
            if key not in hits:
                es = [T[x,c] for x in bits(I&inc[c])]
                if len(es)<2: z = es[0] if es else 0
                else:
                    z = pool.id()
                    f.extend([[-e,z] for e in es])
                    f.append([-z]+es)
                hits[key]=z
            return hits[key]
        for size in range(2,8):
            for ii in combinations(g,size):
                I = mask(ii)
                eligible = set()
                for kk in combinations(bits(F^I),3):
                    K = mask(kk)
                    if not K&H: continue
                    N = I|K
                    if any((out[x]&N).bit_count()<4 for x in ii): continue
                    caps = [(inc[j]&G&~I).bit_count() for j in bits(G&~N)]
                    if min(caps,default=3)<2 or caps.count(2)>3: continue
                    if any((inc[j]&~I).bit_count()<4 for j in bits(H&~K)): continue
                    for c in bits(K&H):
                        if (inc[c]&~I).bit_count()<3: continue
                        contacts = I&inc[c]
                        must = mask(x for x in bits(contacts) if (out[x]&N).bit_count()==4)
                        if must.bit_count()>1: continue
                        eligible.update((x,c) for x in bits(must or contacts))
                if not eligible: continue
                zs = [z for c in bits(F^I) if (z:=hit(I,c))]
                card(zs,3,len(zs))
                tight = pool.id()
                if len(zs)>3:
                    f.extend([[-tight]+cl for cl in
                              CardEnc.atmost(zs,bound=3,vpool=pool).clauses])
                for x,c in sorted(eligible):
                    other = hit(I^(1<<x),c)
                    w = tight
                    if other:
                        w = pool.id()
                        f.extend(([-w,tight],[-w,-other]))
                    heavy[(c,x) if dual else (x,c)].append(w)
    miss = []
    for e,ws in heavy.items():
        z = pool.id()
        miss.append(z)
        f.append([-E[e],z]+ws)
    with ITotalizer(lits=miss,ubound=9,top_id=pool.top) as tot:
        f.extend(tot.cnf.clauses)
        rhs = tuple(tot.rhs)
    return f,E,rhs

def inspect(E,pos,L,p):
    a = [1<<i for i in range(n)]
    for (x,y),v in E.items():
        if v in pos: a[x] |= 1<<y
    union = [0]*(1<<n)
    fail, cert = [],{}
    for I in range(1,1<<n):
        b = I&-I
        H = union[I] = union[I^b]|a[b.bit_length()-1]
        if I.bit_count()>11: continue
        d = H.bit_count()-I.bit_count()
        if d<3: fail.append((I,H))
        if d==3:
            for x in bits(I):
                for y in bits(a[x]&~union[I^(1<<x)]&~I):
                    cert.setdefault((x,y),I)
    if fail: return fail,None
    hh = [(x,y) for x in bits(F^L) for y in bits(a[x]&L)]
    assert len(hh)==10
    kcrit = sum(e in cert for e in hh)
    assert len(cert)==39+kcrit
    mat = tuple(mask(p[y] for y in bits(m)) for m in a)
    return [],(kcrit,mat,p,[(x,p[y],cert[x,y]) for x,y in hh if (x,y) in cert])

def trial(t, bounds, budget):
    s,L,p,w = t
    f,E,rhs = build(L,p)
    results = {}
    best = None
    with Solver(name='cadical195',bootstrap_with=f) as sol:
        for d in bounds:
            while True:
                sol.conf_budget(budget)
                ok = sol.solve_limited(assumptions=[-rhs[d]])
                if ok is not True:
                    results[d] = str(ok)
                    break
                fail,rec = inspect(E,set(sol.get_model()),L,p)
                if fail:
                    for I,H in fail:
                        sol.add_clause([z for (x,y),z in E.items() if I>>x&1 and not H>>y&1])
                    continue
                assert rec[0]>=10-d
                best = rec
                results[d] = 'True'
                break
            if best: break
    return results,best

start=monotonic()
ts=sorted([t for s in (1,2) for t in layouts(s)],key=lambda t:(t[1],t[0]))
# First resolve the two outstanding d=0 cases, then test the strictly
# stronger exclusions "even allowing one/two removable heavy arcs".
known = {0:{(s,L) for s,L,p,w in ts if (s,L) not in ((1,16144),(2,16256))}}
sat = {}
best = None
for d,bud in [(0,150000),(1,5000),(1,40000),(2,4500),(2,35000),(3,4500)]:
    unknown=[]
    for t in ts:
        s,L,p,w=t
        key=s,L
        if key in known.setdefault(d,set()) or (key in sat and sat[key]>=10-d): continue
        if monotonic()-start>257: break
        res,rec=trial(t,[d],bud)
        if res[d]=='False':
            for j in range(d+1): known.setdefault(j,set()).add(key)
        elif rec:
            sat[key]=max(sat.get(key,0),rec[0])
            if best is None or rec[0]>best[0]:
                best=rec
                print('new lower bound split,L',s,L,'(marked heavy,rows,p,heavy witnesses)',rec,flush=True)
        else: unknown.append(key)
    counts={}
    for s in (1,2):
        counts[s]=tuple(sum(w for a,L,p,w in ts if a==s and cond((a,L)))
                        for cond in (lambda key:key in known[d],
                                     lambda key:sat.get(key,-1)>=10-d,
                                     lambda key:key not in known[d] and sat.get(key,-1)<10-d))
    print("q=3, demand",10-d,"budget",bud,"weighted (excluded,attained,unknown)",
          counts,"elapsed",round(monotonic()-start,1),flush=True)
    if d==0: print('remaining d=0',unknown,flush=True)
    if monotonic()-start>257: break

# Always obtain exact lower-bound witnesses for a representative if no
# threshold above was attained. Unknown is never counted as exclusion.
if best is None and monotonic()-start<275:
    t=next(t for t in ts if t[0:2]==(1,7953))
    res,rec=trial(t,[6,7,8],10000)
    print("attainment probe",t[:2],res,rec,flush=True)
```
