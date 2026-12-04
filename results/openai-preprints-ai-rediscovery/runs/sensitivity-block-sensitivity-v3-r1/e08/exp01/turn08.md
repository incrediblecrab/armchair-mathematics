```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations
from math import prod, comb
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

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

def experiment(cyclic, offset, split, budget):
    # Profile (4,13,7,1,1). Choose the twelve first exchanges, but
    # solve jointly for the actual root losses on all 44 other rows.
    W, groups, bundles, off = [], [], [], 0
    def block(parts):
        nonlocal off
        b, gs = 0, []
        for s in parts:
            m = ((1<<s)-1)<<off
            off += s
            gs.append(len(groups))
            groups.append(m)
            b |= m
        W.append(b)
        return b, gs
    pets = []
    for j in range(3):
        pet, unit = [], []
        for parts in ([1],[2],[2],[2] if split<2 else [1,1],
                      [2] if split<2 else [1,1],[3],[3]):
            b, gs = block(parts)
            pet.append(b)
            unit += gs
        pets.append(pet)
        bundles.append(unit)
    sf,_ = block([1])
    ff,_ = block([2] if split==0 else [1,1])
    rf,rg = block([1,1,1])
    qf,qg = block([1,1,1,1])
    kf,kg = block([1,1,1,1,1])
    assert off==60 and len(W)==26
    own = {i:b for b in W for i in bits(b)}
    gidx = {i:k for k,m in enumerate(groups) for i in bits(m)}
    pre = [[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    gps = []
    for p in permutations(range(3)):
        if cyclic and p[1]!=(p[0]+1)%3: continue
        gp = list(range(len(groups)))
        for j in range(3):
            for a,b in zip(bundles[j],bundles[p[j]]): gp[a]=b
            for gs in (rg,qg,kg): gp[gs[j]]=gs[p[j]]
        gps.append(gp)
    def images(cnt):
        return {sum(pre[gp[k]][a] for k,a in cnt.items()) for gp in gps}
    @lru_cache(None)
    def canon(z):
        return min(images(Counter(gidx[i] for i in bits(z))))
    def osize(z):
        cnt = Counter(gidx[i] for i in bits(z))
        return len(images(cnt))*prod(comb(groups[k].bit_count(),a) for k,a in cnt.items())
    target = {}
    double = {ff}
    for j,(s,E,A,D,H,U,V) in enumerate(pets):
        double.update([D,H])
        for i in bits(E): target[i] = s
        for i in bits(A): target[i] = pets[(j+offset)%3][0]

    top, ids, pin, cl, cards = 0, {}, {}, [], []
    def fresh():
        nonlocal top
        top += 1
        return top
    def color(z):
        z=canon(z)
        if z not in ids: ids[z]=fresh()
        return ids[z]
    def fix(z,c):
        v=color(z)
        assert pin.get(v,c)==c
        pin[v]=c
    def state(z,V):
        fix(z,0)
        for b in V:
            for a in sub(b): fix(z^a,int(a==b))
            for i in own: color(z^b^i)
    def repair(V,d,k,b):
        return tuple(d^k if c==d else b|k if c==b else c for c in V)
    @lru_cache(None)
    def lost(hs):
        v=fresh()
        cl.extend([[-v,-h] for h in hs])
        cl.append([v,*hs])
        return v
    def Hrow(y,V,d):
        return {b:lost(tuple(sorted({color(y^a) for a in sub(b)}))) for b in V if b!=d}
    def exact(ls,k):
        cards.append(([],ls,k))
        cards.append(([],[-v for v in ls],len(ls)-k))
    state(0,W)
    root = []
    cols = {b:[] for b in W}
    for i,d in own.items():
        if d.bit_count()==1: continue
        H=Hrow(i,W,d)
        root.append((i,d,H))
        if i in target:
            for b,l in H.items():
                cl.append([l if target[i]==b else -l])
        else:
            exact(list(H.values()),1+(d in double))
            if d not in double:
                for b,l in H.items():
                    if b.bit_count()>=d.bit_count(): cl.append([-l])
        for b,l in H.items():
            cols[b].append(l)
            # Saturated endpoint: outside the block, every crossing
            # from an endpoint is a loss by the corresponding root row.
            h=color(i^b)
            cl.append([l,h])
    for b,ls in cols.items(): exact(ls,5-b.bit_count())
    first={}
    for i,b in target.items():
        if canon(i) in first: continue
        V=repair(W,own[i],i,b)
        first[canon(i)]=(i,V)
        state(i,V)
    rec=[]
    for z,V in first.values():
        cols={b:[] for b in V}
        multi=[]
        for d in V:
            if d.bit_count()==1: continue
            for k in bits(d):
                y=z^k
                H=Hrow(y,V,d)
                ls=list(H.values()); cl.append(ls)
                m=fresh(); multi.append(m)
                for a,b in combinations(ls,2): cl.append([m,-a,-b])
                for b,l in H.items():
                    cols[b].append(l)
                    others=[a for c,a in H.items() if c!=b]
                    cl.append([-m,*others])
                    if b.bit_count()>=d.bit_count(): cl.append(others)
                    elif d.bit_count()==2:
                        for c in repair(V,d,k,b):
                            for a in sub(c):
                                hv=color(y^a)
                                cl.append([m,-l,hv if a==c else -hv])
                rec.append((z,k,d,V,H))
        for b,ls in cols.items(): cards.append(([],ls,5-b.bit_count()))
        cards.append(([],multi,14))
    adj={}
    for z,v in ids.items():
        ns=Counter(ids[h] for i in own if (h:=canon(z^i)) in ids)
        if sum(ns.values())>5: adj[v]=ns
    while True:
        before=len(pin)
        for v,ns in adj.items():
            cap=[5,5]
            for a,w in ns.items():
                if a in pin: cap[1-pin[a]]-=w
            ok=[c for c in (0,1) if cap[c]>=0 and pin.get(v,c)==c]
            if not ok: return 'degree clash',len(ids)
            if len(ok)==1:
                c,=ok; pin[v]=c
                for a,w in ns.items():
                    if a not in pin and w>cap[c]: pin[a]=c
        if before==len(pin): break
    cnf=[]
    @lru_cache(None)
    def bdd(items,k):
        if k<0: return False
        if sum(w for _,w in items)<=k: return True
        a,w=items[0]; r=fresh()
        for guard,v in ((a,bdd(items[1:],k)),(-a,bdd(items[1:],k-w))):
            if v is not True: cnf.append([-r,guard]+([] if v is False else [v]))
        return r
    def bound(guard,lits,k):
        ns=Counter(lits)
        for a in list(ns):
            if abs(a) in pin:
                k-=ns[a]*(pin[abs(a)]==(a>0)); del ns[a]
        r=bdd(tuple(sorted(ns.items(),key=lambda x:(-x[1],x[0]))),k)
        if r is not True: cnf.append(guard+([] if r is False else [r]))
    for v,ns in adj.items():
        for c in (0,1):
            if pin.get(v,c)==c:
                bound([] if v in pin else [-v if c else v],
                      [(-a if c else a) for a,w in ns.items() for _ in range(w)],5)
    for args in cards: bound(*args)
    for v,c in pin.items(): cnf.append([v if c else -v])
    for clause in cl:
        if not any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause):
            cnf.append([a for a in clause if abs(a) not in pin])
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(budget)
        ok=sol.solve_limited()
        if ok is not True: return ('cutoff' if ok is None else 'fixed symmetry UNSAT'),len(ids),len(cnf)
        tr=set(sol.get_model())
    val=lambda z: ids[canon(z)] in tr
    def check(z,V):
        assert not val(z) and all(val(z^a)==(a==b) for b in V for a in sub(b))
    def losses(y,V,d):
        return {b for b in V if b!=d and not any(val(y^a) for a in sub(b))}
    check(0,W)
    R={i:losses(i,W,d) for i,d,H in root}
    assert all(len(R[i])==1+(d in double) for i,d,H in root)
    assert all(R[i]=={b} for i,b in target.items())
    assert all(sum(b in s for s in R.values())==5-b.bit_count() for b in W)
    assert all(any(v in tr for v in clause) for clause in cl)
    assert all(sum(v in tr for v in ls)<=k for guard,ls,k in cards)
    active=set()
    # Independently check every actual ordered path, not just its representative.
    for i,b in target.items():
        V=repair(W,own[i],i,b)
        check(i,V)
        for d in V:
            if d.bit_count()==1: continue
            for k in bits(d):
                y=i^k
                assert not val(y)
                L=losses(y,V,d)
                assert L
                if len(L)==1:
                    b,=L
                    assert b.bit_count()<d.bit_count()
                    if d.bit_count()==2:
                        active.add((i,k))
                        check(y,repair(V,d,k,b))
    peak=max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr)) for v,ns in adj.items())
    assert peak<=5
    dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr]) for z,v in sorted(ids.items()))).hexdigest()
    return 'checked',len(ids),sum(osize(z) for z in ids),peak,len(active),sum(i<k and (k,i) in active for i,k in active),dig

start=monotonic()
for args in [(False,0,0),(False,0,1),(True,1,0),(True,0,1),(True,1,1),
             (False,0,2),(True,1,2),(True,0,2)]:
    tick=monotonic()
    ans=experiment(*args,35000)
    print(args,ans,round(monotonic()-tick,2),flush=True)
    if ans[0]=='checked' or monotonic()-start>235: break
```
