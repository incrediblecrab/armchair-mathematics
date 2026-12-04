```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from math import comb, prod
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        i=m&-m
        yield i
        m-=i

def subs(m):
    a=m
    while a:
        yield a
        a=(a-1)&m

def search(profile,g,split,mode,seed,budget):
    d,e,h,t=profile
    rng=Random(seed)
    W,F,B,T=[],[],[],{}
    off=0
    for q,(s,r) in enumerate([(1,4),(2,d-7),(2,7),(3,e),(4,h),(5,t)]):
        bs=[]
        for _ in range(r):
            b=((1<<s)-1)<<off
            off+=s
            W.append(b); bs.append(b); T[b]=q
        reserve=g if q==split and r>=g else 0
        while len(bs)>=g+reserve:
            B.append(bs[:g]); bs=bs[g:]
        F+=bs
    own={i:b for b in W for i in bits(b)}
    D=[i for i in own if T[own[i]]]
    perms=[]
    for p in permutations(range(g)):
        mp={i:i for i in own}
        for fam in B:
            for j,b in enumerate(fam):
                mp.update(zip(bits(b),bits(fam[p[j]])))
        for b in F:
            if mode==1 or (mode==2 and T[b]==2) or (mode==3 and T[b]!=2):
                a=list(bits(b))
                for j in range(0,len(a)-g+1,g):
                    mp.update((a[j+k],a[j+p[k]]) for k in range(g))
        bp={b:sum(mp[i] for i in bits(b)) for b in W}
        perms.append((mp,bp))
    top=0
    def fresh():
        nonlocal top
        top+=1
        return top
    arcs=[(i,b) for i in D for b in W if b!=own[i] and
          (T[own[i]]==2 or b.bit_count()<own[i].bit_count())]
    rng.shuffle(arcs)
    orb,A,C={}, {}, []
    for i,b in arcs:
        rep=min((mp[i],bp[b]) for mp,bp in perms)
        if rep not in orb: orb[rep]=fresh()
        A[i,b]=orb[rep]
    def eq(ls,k):
        nonlocal top
        if not ls or len(ls)<k:
            if k: C.append([])
        else:
            c=CardEnc.equals(ls,k,top_id=top,encoding=EncType.seqcounter)
            top=max(top,c.nv); C.extend(c.clauses)
    for i in D: eq([v for (j,b),v in A.items() if j==i],1+(T[own[i]]==2))
    for b in W: eq([v for (j,c),v in A.items() if c==b],5-b.bit_count())
    with Solver(name='cadical195',bootstrap_with=C) as sol:
        if not sol.solve(): return 'no schedule',
        tests=[(i,j) for b in W for i,j in combinations(bits(b),2)]
        rng.shuffle(tests)
        for i,j in tests:
            v=fresh()
            for b in W:
                if (i,b) in A and A[i,b]!=A[j,b]:
                    a,c=A[i,b],A[j,b]
                    sol.add_clause([-v,-a,c]); sol.add_clause([-v,a,-c])
            sol.add_clause([v if sol.solve(assumptions=[v]) else -v])
        assert sol.solve()
        tr=set(sol.get_model())
    loss={i:frozenset(b for b in W if A.get((i,b)) in tr) for i in D}
    assert all(len(ls)==1+(T[own[i]]==2) for i,ls in loss.items())
    assert all(sum(b in ls for ls in loss.values())==5-b.bit_count() for b in W)
    assert all({bp[b] for b in loss[i]}==loss[mp[i]] for mp,bp in perms for i in D)

    groups=[]
    for b in W:
        dic=defaultdict(int)
        for i in bits(b): dic[loss.get(i)] |= i
        groups+=list(dic.values())
    gi={i:k for k,m in enumerate(groups) for i in bits(m)}
    gp=[tuple(gi[mp[m&-m]] for m in groups) for mp,bp in perms]
    pre=[[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    def images(cnt):
        return {sum(pre[p[k]][a] for k,a in cnt.items()) for p in gp}
    @lru_cache(None)
    def canon(z):
        return min(images(Counter(gi[i] for i in bits(z))))
    def orbit_size(z):
        cnt=Counter(gi[i] for i in bits(z))
        return len(images(cnt))*prod(comb(groups[k].bit_count(),a) for k,a in cnt.items())

    ids,pin,cl={}, {}, []
    top=0
    def color(z):
        z=canon(z)
        if z not in ids: ids[z]=fresh()
        return ids[z]
    def fix(z,b):
        v=color(z)
        if pin.get(v,b)!=b: raise ValueError('incompatible pins')
        pin[v]=b
    def state(z,V):
        fix(z,0)
        for b in V:
            for a in subs(b): fix(z^a,int(a==b))
            for i in own: color(z^b^i)
    def repair(V,d,k,b):
        return tuple(d^k if a==d else b|k if a==b else a for a in V)
    state(0,W)
    for i in D:
        for b in W:
            if b&i: continue
            fix(i^b,int(b not in loss[i]))
            for a in subs(b):
                color(i^a)
                if b in loss[i]: fix(i^a,0)
    first={}
    for i in D:
        if T[own[i]]==1 and canon(i) not in first:
            b,=loss[i]
            V=repair(W,own[i],i,b)
            first[canon(i)]=(i,V)
            state(i,V)
    @lru_cache(None)
    def lost(hs):
        v=fresh()
        cl.extend([[-v,-h] for h in hs])
        cl.append([v,*hs])
        return v
    extra,rec=[],[]
    for z,V in first.values():
        multi,cols=[],defaultdict(list)
        for donor in V:
            if donor.bit_count()<2: continue
            for k in bits(donor):
                y=z^k
                H={b:lost(tuple(sorted({color(y^a) for a in subs(b)}))) for b in V if b!=donor}
                ls=list(H.values()); cl.append(ls)
                m=fresh(); multi.append(m)
                for a,b in combinations(ls,2): cl.append([m,-a,-b])
                for b,l in H.items():
                    cols[b].append(l)
                    others=[v for c,v in H.items() if c!=b]
                    cl.append([-m,*others])
                    if b.bit_count()>=donor.bit_count(): cl.append(others)
                    elif donor.bit_count()==2:
                        u=fresh()
                        cl.extend(([-u,-m],[-u,l],[u,m,-l]))
                        for c in repair(V,donor,k,b):
                            for a in subs(c):
                                hv=color(y^a)
                                cl.append([-u,hv if a==c else -hv])
                rec.append((z,k,donor,V,H))
        extra.extend((ls,5-b.bit_count()) for b,ls in cols.items())
        extra.append((multi,14))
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
        if len(pin)==before: break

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
    for ls,k in extra: bound([],ls,k)
    for v,c in pin.items(): cnf.append([v if c else -v])
    for clause in cl:
        if not any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause):
            cnf.append([a for a in clause if abs(a) not in pin])
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(budget)
        ok=sol.solve_limited()
        if ok is not True: return ('cutoff' if ok is None else 'fixed ansatz UNSAT'),len(ids)
        tr=set(sol.get_model())
    def val(z): return ids[canon(z)] in tr
    assert all((v in tr)==c for v,c in pin.items())
    assert all(any(a in tr for a in clause) for clause in cl)
    assert all(sum(a in tr for a in ls)<=k for ls,k in extra)
    peak=max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr)) for v,ns in adj.items())
    assert peak<=5
    def check_state(z,V):
        assert not val(z) and all(val(z^a)==(a==b) for b in V for a in subs(b))
    check_state(0,W)
    for i in D:
        assert {b for b in W if b!=own[i] and not any(val(i^a) for a in subs(b))}==loss[i]
    active=set()
    for z,V in first.values(): check_state(z,V)
    for z,k,donor,V,H in rec:
        y=z^k
        assert not val(y)
        losses=[b for b in H if all(not val(y^a) for a in subs(b))]
        assert losses and all((v in tr)==(b in losses) for b,v in H.items())
        if len(losses)==1:
            b,=losses
            assert b.bit_count()<donor.bit_count()
            if donor.bit_count()==2:
                check_state(y,repair(V,donor,k,b))
                # Ordered pairs are canonized under one simultaneous permutation,
                # not by canonizing their two coordinates independently.
                for mp,_ in perms:
                    a,c=mp[z],mp[k]
                    if z==k:
                        active.update((u,u) for u in bits(groups[gi[a]]))
                    else:
                        active.update((u,v) for u in bits(groups[gi[a]]) for v in bits(groups[gi[c]]) if u!=v)
    diamonds=sum(i<j and (j,i) in active for i,j in active)
    dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr]) for z,v in sorted(ids.items()))).hexdigest()
    return 'checked',len(ids),sum(orbit_size(z) for z in ids),peak,len(active),diamonds,dig

profiles=[(12,9,0,1),(13,6,3,0),(13,7,1,1)]
start=monotonic()
for pi,p in enumerate(profiles):
    begin=monotonic(); outcomes=Counter()
    configs=([(3,-1,1),(3,-1,0),(3,2,1),(3,0,1),(3,3,1),(2,0,2)] if pi!=1 else
             [(3,2,1),(3,3,1),(3,0,1),(3,1,1),(2,2,2),(2,0,2),(3,2,0)])
    for run in range(40):
        g,split,mode=configs[run%len(configs)]
        try: ans=search(p,g,split,mode,8675309+run,18000)
        except ValueError as ex: ans=(str(ex),)
        outcomes[ans[0]]+=1
        if ans[0]=='checked':
            print(p,(g,split,mode,8675309+run),ans,flush=True)
            break
        if run<3: print(p,run,ans,flush=True)
        if monotonic()-begin>75 or monotonic()-start>235: break
    print(p,dict(outcomes),round(monotonic()-begin,2),flush=True)
```
