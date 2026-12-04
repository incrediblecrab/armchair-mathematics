```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from time import monotonic
from math import comb, prod
from hashlib import sha256
from pysat.solvers import Solver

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

def test(pattern,fixed_good,cyclic,trip_split,offset,budget):
    # A row, not an entire pair, can be a first exchange. Pattern entries
    # are strings of length two: '-' nonunique, 's' mobile singleton,
    # 'f' fixed singleton. Root endpoint capacities need not be saturated.
    groups=[]; W=[]; n=0
    def block(sizes):
        nonlocal n
        b=0; gs=[]
        for s in sizes:
            m=((1<<s)-1)<<n; n+=s; b|=m
            gs.append(len(groups)); groups.append(m)
        W.append(b)
        return b,gs
    units=[]; petals=[]
    for j in range(3):
        unit=[]; pet=[]
        for sizes in [[1]]+[[2] if row[0]==row[1] else [1,1]
                             for row in pattern]+[([2,1] if trip_split else [3])]*2:
            b,gs=block(sizes); pet.append(b); unit+=gs
        units.append(unit); petals.append(pet)
    sf,_=block([1])
    ff,_=block([1,1])
    rf,rg=block([1,1,1])
    qf,qg=block([1,1,1,1])
    kf,kg=block([1,1,1,1,1])
    dirs=tuple(bits((1<<n)-1))
    own={i:b for b in W for i in bits(b)}
    assert len(W)==26 and n==60
    targets={}
    for j,pet in enumerate(petals):
        for r,(b,pat) in enumerate(zip(pet[1:5],pattern)):
            for i,ch in zip(bits(b),pat):
                if ch!='-':
                    targets[i]=sf if ch=='f' else petals[(j+offset*r)%3][0]
    for i in list(bits(ff))[:fixed_good]: targets[i]=sf
    if max(Counter(targets.values()).values())>4: return 'bad target counts',
    gi={i:k for k,m in enumerate(groups) for i in bits(m)}
    pref=[[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    gps=[]
    for p in permutations(range(3)):
        if cyclic and p[1]!=(p[0]+1)%3: continue
        gp=list(range(len(groups)))
        for j in range(3):
            for a,b in zip(units[j],units[p[j]]): gp[a]=b
            for gs in (rg,qg,kg): gp[gs[j]]=gs[p[j]]
        gps.append(gp)
    def images(cnt):
        return {sum(pref[p[k]][a] for k,a in cnt.items()) for p in gps}
    @lru_cache(None)
    def canon(z):
        return min(images(Counter(gi[i] for i in bits(z))))
    def orbit(z):
        cnt=Counter(gi[i] for i in bits(z))
        return len(images(cnt))*prod(comb(groups[k].bit_count(),v) for k,v in cnt.items())
    ids={}; pin={}; cl=[]; cards=[]; top=0
    def fresh():
        nonlocal top
        top+=1
        return top
    def color(z):
        z=canon(z)
        if z not in ids: ids[z]=fresh()
        return ids[z]
    def fix(v,c):
        if pin.get(v,c)!=c: raise ValueError('clashing units')
        pin[v]=c
    def state(z,V):
        fix(color(z),0)
        for b in V:
            for a in subs(b): fix(color(z^a),int(a==b))
            for i in dirs: color(z^b^i)
    def repair(V,d,k,b):
        return tuple(d^k if c==d else b|k if c==b else c for c in V)
    @lru_cache(None)
    def lost(hs):
        v=fresh()
        cl.extend([[-v,-h] for h in hs])
        cl.append([v,*hs])
        return v
    def Hrow(y,V,d):
        return {b:lost(tuple(sorted({color(y^a) for a in subs(b)}))) for b in V if b!=d}
    state(0,W)
    first=[]
    seen=set()
    for i,b in targets.items():
        if canon(i) in seen: continue
        seen.add(canon(i))
        V=repair(W,own[i],i,b)
        first.append((i,V)); state(i,V)
    for z,V in [(0,W)]+first:
        cols={b:[] for b in V}
        for d in V:
            if d.bit_count()==1: continue
            for k in bits(d):
                y=z^k
                H=Hrow(y,V,d)
                ls=list(H.values())
                for b,l in H.items(): cols[b].append(l)
                if z==0 and k in targets:
                    for b,l in H.items(): fix(l,int(b==targets[k]))
                    continue
                cl.append(ls)
                # m may be asserted only if at least two blocks actually
                # lose every nonempty subset. This direction alone suffices.
                m=fresh()
                if z==0 and d.bit_count()==2: fix(m,1)
                for b,l in H.items():
                    others=[v for c,v in H.items() if c!=b]
                    cl.append([-m,*others])
                    if b.bit_count()>=d.bit_count():
                        cl.append([m,-l])
                    elif d.bit_count()==2 and z!=0:
                        for c in repair(V,d,k,b):
                            for a in subs(c):
                                hv=color(y^a)
                                cl.append([m,-l,hv if a==c else -hv])
        cards.extend(([],ls,5-b.bit_count()) for b,ls in cols.items())
    adj={}
    for z,v in ids.items():
        ns=Counter(ids[h] for i in dirs if (h:=canon(z^i)) in ids)
        if sum(ns.values())>5: adj[v]=ns
    while True:
        before=len(pin)
        for v,ns in adj.items():
            cap=[5,5]
            for a,w in ns.items():
                if a in pin: cap[1-pin[a]]-=w
            ok=[b for b in (0,1) if cap[b]>=0 and pin.get(v,b)==b]
            if not ok: return 'degree clash',len(ids)
            if len(ok)==1:
                b,=ok; fix(v,b)
                for a,w in ns.items():
                    if a not in pin and w>cap[b]: fix(a,b)
        rem=[]
        for clause in cl:
            if any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause): continue
            ls=[a for a in clause if abs(a) not in pin]
            if not ls: return 'clause clash',len(ids)
            if len(ls)==1: fix(abs(ls[0]),int(ls[0]>0))
            else: rem.append(ls)
        cl=rem
        for _,ls,k in cards:
            left=k-sum(pin.get(a,0) for a in ls)
            if left<0: return 'loss capacity clash',len(ids)
            for a,w in Counter(ls).items():
                if a not in pin and w>left: fix(a,0)
        if before==len(pin): break
    cnf=cl[:]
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
        for a,w in list(ns.items()):
            if abs(a) in pin:
                k-=w*(pin[abs(a)]==(a>0)); del ns[a]
        r=bdd(tuple(sorted(ns.items(),key=lambda x:(-x[1],x[0]))),k)
        if r is not True: cnf.append(guard+([] if r is False else [r]))
    for args in cards: bound(*args)
    for v,ns in adj.items():
        for b in (0,1):
            if pin.get(v,b)==b:
                bound([] if v in pin else [-v if b else v],
                      [(-a if b else a) for a,w in ns.items() for _ in range(w)],5)
    cnf.extend([[v if b else -v] for v,b in pin.items()])
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(budget)
        ok=sol.solve_limited()
        if ok is not True: return ('cutoff' if ok is None else 'fixed ansatz UNSAT'),len(ids),len(cnf)
        tr=set(sol.get_model())
    val=lambda z: ids[canon(z)] in tr
    def check(z,V):
        assert not val(z) and all(val(z^a)==(a==b) for b in V for a in subs(b))
    prodpaths=set(); rootloss=0
    for z,V in [(0,W)]+[(i,repair(W,own[i],i,b)) for i,b in targets.items()]:
        check(z,V); cap=Counter()
        for d in V:
            if d.bit_count()==1: continue
            for k in bits(d):
                y=z^k
                assert not val(y)
                L=[b for b in V if b!=d and not any(val(y^a) for a in subs(b))]
                assert L
                cap.update(L)
                if not z:
                    rootloss+=len(L)
                    if k in targets: assert L==[targets[k]]
                    elif d.bit_count()==2: assert len(L)>=2
                if len(L)==1:
                    b,=L
                    assert b.bit_count()<d.bit_count()
                    if d.bit_count()==2:
                        check(y,repair(V,d,k,b))
                        if z: prodpaths.add((z,k))
        assert all(cap[b]<=5-b.bit_count() for b in V)
    peak=max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr)) for v,ns in adj.items())
    assert peak<=5
    dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr]) for z,v in sorted(ids.items()))).hexdigest()
    return ('checked',len(ids),sum(orbit(z) for z in ids),peak,rootloss,len(targets),
            len(prodpaths),sum(i<k and (k,i) in prodpaths for i,k in prodpaths),dig)

pats=[('ss','ss','--','--'),('ss','s-','s-','--'),('s-','s-','s-','s-'),
      ('ss','ss','f-','--'),('ss','s-','s-','f-'),('ss','sf','s-','--'),
      ('ss','s-','f-','--'),('s-','s-','s-','f-')]
jobs=[(3,0,False,False,0),(0,2,False,False,0),(1,2,False,False,0),
      (6,1,False,False,0),(7,1,False,False,0),(2,2,False,False,0),
      (4,0,False,False,0),(5,1,False,False,0),(0,1,True,False,1),
      (3,1,True,False,1),(1,1,True,False,1),(4,1,True,False,1)]
start=monotonic()
for j,fg,cy,sp,off in jobs+[(j,fg,cy,True,off) for j,fg,cy,_,off in jobs]:
    tick=monotonic()
    try: ans=test(pats[j],fg,cy,sp,off,45000)
    except ValueError as ex: ans=(str(ex),)
    print((j,fg,cy,sp,off),ans,round(monotonic()-tick,2),flush=True)
    if ans[0]=='checked' or monotonic()-start>232: break
```
