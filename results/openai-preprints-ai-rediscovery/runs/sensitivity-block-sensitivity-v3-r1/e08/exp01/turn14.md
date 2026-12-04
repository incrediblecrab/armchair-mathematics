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

def test(profile,pat,fg,cy,sp,offset,budget):
    d,e,h,t=profile
    groups=[]; W=[]; n=0
    def block(parts):
        nonlocal n
        b=0; gs=[]
        for s in parts:
            m=((1<<s)-1)<<n; n+=s; b|=m
            gs.append(len(groups)); groups.append(m)
        W.append(b)
        return b,gs
    units=[]; petals=[]
    for j in range(3):
        unit=[]; pet=[]
        for parts in ([[1]]+[[2] if row[0]==row[1] else [1,1] for row in pat]+
                      [([2,1] if sp else [3])]*(e//3)+[[4]]*(h//3)+[[5]]*(t//3)):
            b,gs=block(parts); pet.append(b); unit+=gs
        units.append(unit); petals.append(pet)
    sf,_=block([1])
    fixedpairs=[block([1,1])[0] for _ in range(d%3)]
    mobile=[]
    for sz,count in [(3,e%3),(4,h%3),(5,t%3)]:
        for _ in range(count):
            b,gs=block([1]*sz)
            mobile.append(gs[:3])
    own={i:b for b in W for i in bits(b)}
    assert len(own)==n==60 and len(W)==26
    target={}
    for j,pet in enumerate(petals):
        for r,(b,row) in enumerate(zip(pet[1:],pat)):
            for i,ch in zip(bits(b),row):
                if ch!='-': target[i]=sf if ch=='f' else petals[(j+offset*r)%3][0]
    for i in [i for b in fixedpairs for i in bits(b)][:fg]: target[i]=sf
    if max(Counter(target.values()).values())>4 or len(target)<2*d-14: return ('capacities',)
    gi={i:k for k,m in enumerate(groups) for i in bits(m)}
    pref=[[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    gps=[]
    for p in permutations(range(3)):
        if cy and p[1]!=(p[0]+1)%3: continue
        gp=list(range(len(groups)))
        for j in range(3):
            for a,b in zip(units[j],units[p[j]]): gp[a]=b
            for gs in mobile: gp[gs[j]]=gs[p[j]]
        gps.append(gp)
    def images(cnt):
        return {sum(pref[p[k]][a] for k,a in cnt.items()) for p in gps}
    @lru_cache(None)
    def canon(z):
        return min(images(Counter(gi[i] for i in bits(z))))
    def osize(z):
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
        if pin.get(v,c)!=c: raise ValueError('pin clash')
        pin[v]=c
    def state(z,V):
        fix(color(z),0)
        for b in V:
            for a in subs(b): fix(color(z^a),int(a==b))
            for i in own: color(z^b^i)
    def transfer(V,d,k,b):
        return tuple(d^k if c==d else b|k if c==b else c for c in V)
    @lru_cache(None)
    def lost(hs):
        v=fresh()
        cl.extend([[-v,-h] for h in hs])
        cl.append([v,*hs])
        return v
    state(0,W)
    first={}
    for i,b in target.items():
        if canon(i) in first: continue
        V=transfer(W,own[i],i,b)
        first[canon(i)]=(i,V); state(i,V)
    for z,V in [(0,W)]+list(first.values()):
        cols={b:[] for b in V}
        for donor in V:
            if donor.bit_count()==1: continue
            for k in bits(donor):
                y=z^k
                m=fresh()
                H={}; proper=set()
                for b in V:
                    if b==donor: continue
                    hs=set()
                    for a in subs(b):
                        hv=color(y^a)
                        hs.add(hv)
                        if a!=b: proper.add(hv)
                    l=H[b]=lost(tuple(sorted(hs)))
                    cols[b].append(l)
                # The strengthened consequence of turn 12 works also on
                # triple, quadruple and quintuple donor rows. A unique loss
                # forbids every exterior proper-subset hit simultaneously.
                cl.extend([[m,-v] for v in proper])
                cl.append(list(H.values()))
                for b,l in H.items():
                    cl.append([-m]+[v for c,v in H.items() if c!=b])
                    if b.bit_count()>=donor.bit_count(): cl.append([m,-l])
                if z==0 and donor.bit_count()==2:
                    fix(m,int(k not in target))
                    if k in target:
                        for b,l in H.items(): fix(l,int(b==target[k]))
        cards.extend((ls,5-b.bit_count()) for b,ls in cols.items())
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
            ok=[b for b in (0,1) if cap[b]>=0 and pin.get(v,b)==b]
            if not ok: return ('degree clash',len(ids))
            if len(ok)==1:
                b,=ok; fix(v,b)
                for a,w in ns.items():
                    if a not in pin and w>cap[b]: fix(a,b)
        rem=[]
        for clause in cl:
            if any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause): continue
            ls=[a for a in clause if abs(a) not in pin]
            if not ls: return ('clause clash',len(ids))
            if len(ls)==1: fix(abs(ls[0]),int(ls[0]>0))
            else: rem.append(ls)
        cl=rem
        for ls,k in cards:
            left=k-sum(pin.get(a,0) for a in ls)
            if left<0: return ('capacity clash',len(ids))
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
    for ls,k in cards: bound([],ls,k)
    for v,ns in adj.items():
        for b in (0,1):
            if pin.get(v,b)==b:
                bound([] if v in pin else [-v if b else v],
                      [(-a if b else a) for a,w in ns.items() for _ in range(w)],5)
    cnf.extend([[v if b else -v] for v,b in pin.items()])
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(budget)
        ok=sol.solve_limited()
        if ok is not True: return ('cutoff' if ok is None else 'fixed ansatz UNSAT',len(ids))
        tr=set(sol.get_model())
    val=lambda z: ids[canon(z)] in tr
    def check(z,V):
        assert not val(z) and all(val(z^a)==(a==b) for b in V for a in subs(b))
    pairs=set(); unique=Counter()
    for z,V in [(0,W)]+[(i,transfer(W,own[i],i,b)) for i,b in target.items()]:
        check(z,V); cap=Counter()
        for donor in V:
            if donor.bit_count()==1: continue
            for k in bits(donor):
                y=z^k
                assert not val(y)
                L=[b for b in V if b!=donor and not any(val(y^a) for a in subs(b))]
                assert L
                cap.update(L)
                if z==0 and donor.bit_count()==2:
                    assert (k in target)==(len(L)==1)
                    if k in target: assert L==[target[k]]
                if len(L)==1:
                    b,=L
                    assert b.bit_count()<donor.bit_count()
                    check(y,transfer(V,donor,k,b))
                    unique[(bool(z),donor.bit_count())]+=1
                    if z and donor.bit_count()==2: pairs.add((z,k))
        assert all(cap[b]<=5-b.bit_count() for b in V)
    peak=max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr)) for v,ns in adj.items())
    assert peak<=5
    dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr]) for z,v in sorted(ids.items()))).hexdigest()
    return ('checked',len(ids),sum(osize(z) for z in ids),peak,len(target),len(pairs),
            sum(i<k and (k,i) in pairs for i,k in pairs),
            sorted(unique.items()),dig)

profiles=[(10,12,0,0),(11,10,1,0),(12,8,2,0),(12,9,0,1),(13,6,3,0),(13,7,1,1)]
start=monotonic()
for p in profiles:
    tick=monotonic()
    pats=([(('ss','f-','--'),0),(('ss','--','--'),2),(('ss','s-','--'),1),
           (('ss','ss','--'),0)] if p[0]<=11 else
          [(('ss','ss','f-','--'),0),(('ss','ss','--','--'),2),
           (('ss','s-','sf','--'),0),(('ss','s-','s-','--'),1)])
    found=False; results=Counter()
    for sp,cy,off in [(False,False,0),(False,True,1),(True,False,0)]:
        for pat,fg in pats:
            try: ans=test(p,pat,fg,cy,sp,off,16000)
            except ValueError as ex: ans=(str(ex),)
            results[ans[0]]+=1
            if ans[0]=='checked':
                print(p,pat,fg,cy,sp,off,ans,flush=True)
                found=True; break
            if monotonic()-tick>33: break
        if found or monotonic()-tick>33: break
    print(p,dict(results),round(monotonic()-tick,2),flush=True)
    if monotonic()-start>228: break
```
