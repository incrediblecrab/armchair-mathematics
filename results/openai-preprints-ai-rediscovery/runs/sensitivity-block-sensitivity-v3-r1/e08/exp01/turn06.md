```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        i = m & -m
        yield i
        m -= i

def sub(m):
    a = m
    while a:
        yield a
        a = (a-1) & m

def instance(d,e,h,t,g):
    # S_g acts diagonally on bundles of g blocks of each kind.
    # For leftover fixed blocks it acts on bundles of g coordinates.
    kinds = [(1,4),(2,d-7),(2,7),(3,e),(4,h),(5,t)]
    W, bundles, fixed, typ = [], [], [], {}
    n = 0
    for q,(s,r) in enumerate(kinds):
        bs = []
        for j in range(r):
            b = ((1<<s)-1)<<n
            bs.append(b)
            typ[b] = q
            n += s
        W += bs
        while len(bs)>=g:
            bundles.append(bs[:g])
            bs = bs[g:]
        fixed += bs
    assert n==60 and len(W)==26
    perm = []
    for p in permutations(range(g)):
        mp = {i:i for b in W for i in bits(b)}
        for fam in bundles:
            for j,b in enumerate(fam):
                mp.update(zip(bits(b),bits(fam[p[j]])))
        for b in fixed:
            a = list(bits(b))
            for j in range(0,len(a)-g+1,g):
                mp.update((a[j+k],a[j+p[k]]) for k in range(g))
        bp = {b:sum(mp[i] for i in bits(b)) for b in W}
        perm.append((mp,bp))
    D = [i for b in W if typ[b] for i in bits(b)]
    own = {i:b for b in W for i in bits(b)}
    return W,typ,perm,D,own

def schedule(W,typ,perm,D,own):
    key, pair, top = {}, {}, 0
    clauses = []
    for i in D:
        for b in W:
            if b==own[i] or (typ[own[i]]!=2 and b.bit_count()>=own[i].bit_count()):
                continue
            k = min((mp[i],bp[b]) for mp,bp in perm)
            if k not in key:
                top += 1
                key[k] = top
            pair[i,b] = key[k]
    def eq(xs,k):
        nonlocal top
        if not xs:
            if k: clauses.append([])
        elif k>len(xs):
            clauses.append([])
        else:
            c = CardEnc.equals(xs,k,top_id=top,encoding=EncType.seqcounter)
            top = max(top,c.nv)
            clauses.extend(c.clauses)
    for i in D:
        eq([pair[i,b] for b in W if (i,b) in pair],1+(typ[own[i]]==2))
    for b in W:
        eq([pair[i,b] for i in D if (i,b) in pair],5-b.bit_count())
    # Greedily preserve extra permutations inside individual blocks.
    with Solver(name='cadical195',bootstrap_with=clauses) as sol:
        if not sol.solve(): return
        for b in W:
            for i,j in combinations(bits(b),2):
                if i not in D: continue
                top += 1
                for c in W:
                    a = pair.get((i,c))
                    v = pair.get((j,c))
                    if a is not None and a!=v:
                        sol.add_clause([-top,-a,v])
                        sol.add_clause([-top,a,-v])
                sol.add_clause([top if sol.solve(assumptions=[top]) else -top])
        assert sol.solve()
        tr = set(sol.get_model())
    loss = {i:frozenset(b for b in W if pair.get((i,b)) in tr) for i in D}
    assert all(len(loss[i])==1+(typ[own[i]]==2) for i in D)
    assert all(sum(b in L for L in loss.values())==5-b.bit_count() for b in W)
    assert all({bp[b] for b in loss[i]}==loss[mp[i]] for mp,bp in perm for i in D)
    return loss

def solve_profile(d,e,h,t,gs,conflicts):
    for g in gs:
        W,typ,perm,D,own = instance(d,e,h,t,g)
        L = schedule(W,typ,perm,D,own)
        if L is not None: break
    else:
        return "no invariant schedule"
    # Exact canonicalization under S_g and the product of symmetric groups
    # permuting coordinates with identical rows inside the same block.
    groups = []
    for b in W:
        part = defaultdict(int)
        for i in bits(b): part[L.get(i)] |= i
        groups.extend(part.values())
    gi = {i:k for k,m in enumerate(groups) for i in bits(m)}
    gp = [[gi[mp[m&-m]] for m in groups] for mp,_ in perm]
    pre = [[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    @lru_cache(None)
    def canon(z):
        count = Counter(gi[i] for i in bits(z))
        return min(sum(pre[p[k]][a] for k,a in count.items()) for p in gp)
    ids, pin, cl = {}, {}, []
    top = 0
    def fresh():
        nonlocal top
        top += 1
        return top
    def color(z):
        z = canon(z)
        if z not in ids: ids[z] = fresh()
        return ids[z]
    def fix(z,b):
        v = color(z)
        if pin.get(v,b)!=b: raise ValueError("state pin clash")
        pin[v] = b
    def state(z,V):
        fix(z,0)
        for b in V:
            for a in sub(b): fix(z^a,int(a==b))
            for n in range(60): color(z^b^(1<<n))
    def repair(B,d,k,b):
        return tuple(d^k if c==d else b|k if c==b else c for c in B)
    state(0,W)
    for i in D:
        for b in W:
            if i&b: continue
            fix(i^b,int(b not in L[i]))
            for a in sub(b):
                color(i^a)
                if b in L[i]: fix(i^a,0)
    first,seen = [],set()
    for i in D:
        if typ[own[i]]!=1 or canon(i) in seen: continue
        seen.add(canon(i))
        b, = L[i]
        V = repair(W,own[i],i,b)
        first.append((i,V))
        state(i,V)
    @lru_cache(None)
    def lost(hs):
        v = fresh()
        cl.extend([[-v,-h] for h in hs])
        cl.append([v,*hs])
        return v
    extra, rec = [], []
    for z,V in first:
        rows,cols = [],{b:[] for b in V}
        for donor in V:
            if donor.bit_count()<2: continue
            for k in bits(donor):
                y = z^k
                H = {b:lost(tuple(sorted({color(y^a) for a in sub(b)})))
                     for b in V if b!=donor}
                ls = list(H.values())
                cl.append(ls)
                m = fresh()
                rows.append(m)
                for a,b in combinations(ls,2): cl.append([m,-a,-b])
                for b,l in H.items():
                    cols[b].append(l)
                    others = [v for a,v in H.items() if a!=b]
                    cl.append([-m,*others])
                    if b.bit_count()>=donor.bit_count(): cl.append(others)
                    elif donor.bit_count()==2:
                        u = fresh()
                        cl.extend(([-u,-m],[-u,l],[u,m,-l]))
                        for c in repair(V,donor,k,b):
                            for a in sub(c):
                                hv = color(y^a)
                                cl.append([-u,hv if a==c else -hv])
                rec.append((y,V,donor,k,H))
        extra.extend((ls,5-b.bit_count()) for b,ls in cols.items())
        extra.append((rows,14))
    adj = {}
    for z,v in ids.items():
        cnt = Counter(ids[a] for j in range(60) if (a:=canon(z^(1<<j))) in ids)
        if sum(cnt.values())>5: adj[v] = cnt
    while True:
        before = len(pin)
        for v,ns in adj.items():
            cap = [5,5]
            for a,w in ns.items():
                if a in pin: cap[1-pin[a]]-=w
            ok = [c for c in (0,1) if cap[c]>=0 and pin.get(v,c)==c]
            if not ok: return ("degree propagation contradiction",g,len(ids))
            if len(ok)==1:
                c, = ok
                pin[v] = c
                for a,w in ns.items():
                    if a not in pin and w>cap[c]: pin[a] = c
        if before==len(pin): break
    cnf = []
    @lru_cache(None)
    def bdd(items,k):
        if k<0: return False
        if sum(w for _,w in items)<=k: return True
        a,w = items[0]
        r = fresh()
        for guard,v in ((a,bdd(items[1:],k)),(-a,bdd(items[1:],k-w))):
            if v is not True: cnf.append([-r,guard]+([] if v is False else [v]))
        return r
    def bound(guard,lits,k):
        ns = Counter(lits)
        for a in list(ns):
            if abs(a) in pin:
                k -= ns[a]*(pin[abs(a)]==(a>0))
                del ns[a]
        r = bdd(tuple(sorted(ns.items(),key=lambda x:(-x[1],x[0]))),k)
        if r is not True: cnf.append(guard+([] if r is False else [r]))
    for v,ns in adj.items():
        for c in (0,1):
            if pin.get(v,c)==c:
                bound([] if v in pin else [-v if c else v],
                      [(-a if c else a) for a,w in ns.items() for _ in range(w)],5)
    for ls,k in extra: bound([],ls,k)
    for v,c in pin.items(): cnf.append([v if c else -v])
    for clause in cl:
        if not any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause):
            cnf.append([a for a in clause if abs(a) not in pin])
    info = (g,len(first),len(ids),len(pin),top,len(cnf))
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(conflicts)
        ok = sol.solve_limited()
        if ok is not True: return ("UNSAT for schedule and symmetry" if ok is False else "cutoff",info)
        tr = set(sol.get_model())
    val = lambda z: ids[canon(z)] in tr
    assert all((v in tr)==c for v,c in pin.items())
    peak = max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr)) for v,ns in adj.items())
    assert peak<=5
    ne = 0
    for y,V,donor,k,H in rec:
        assert not val(y)
        losses = [b for b in H if all(not val(y^a) for a in sub(b))]
        assert losses and all((v in tr)==(b in losses) for b,v in H.items())
        if len(losses)==1:
            b, = losses
            assert b.bit_count()<donor.bit_count()
            if donor.bit_count()==2:
                ne += 1
                assert all(val(y^a)==(a==c) for c in repair(V,donor,k,b) for a in sub(c))
    dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr]) for z,v in sorted(ids.items()))).hexdigest()
    return ("checked two-step coloring",info,peak,ne,dig)

for p,gs in [((11,10,1,0),(4,3,2)),((12,8,2,0),(3,2)),
             ((12,9,0,1),(3,2)),((13,6,3,0),(3,2)),((13,7,1,1),(3,2))]:
    tick = monotonic()
    try: result = solve_profile(*p,gs,30000)
    except ValueError as ex: result = str(ex)
    print(p,result,round(monotonic()-tick,2),flush=True)
```
