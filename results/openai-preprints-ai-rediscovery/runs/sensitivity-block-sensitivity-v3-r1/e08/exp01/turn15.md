```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from time import monotonic
from math import comb, prod
from hashlib import sha256
from pysat.solvers import Solver

def bits(x):
    while x:
        a=x&-x
        yield a
        x-=a

def subs(x):
    a=x
    while a:
        yield a
        a=(a-1)&x

def run(d, mobileS, pat, fg, trip, quad, cyc, delta, budget):
    e,h=(12,0) if d==10 else (6,3)
    W=[]; groups=[]; n=0
    def block(parts):
        nonlocal n
        b=0; gs=[]
        for s in parts:
            m=((1<<s)-1)<<n
            n+=s; b|=m; gs.append(len(groups)); groups.append(m)
        W.append(b)
        return b,gs
    units=[[] for _ in range(3)]
    def family(parts):
        out=[]
        for j in range(3):
            b,gs=block(parts); units[j]+=gs; out.append(b)
        return out
    if mobileS: S=family([1])+[block([1])[0]]
    else: S=[block([1])[0] for _ in range(4)]
    pairs=[family([2] if row[0]==row[1] else [1,1]) for row in pat]
    ff,_=block([1,1])
    for j in range(e//3): family(trip[j%len(trip)])
    if h: family(quad)
    assert n==60 and len(W)==26
    target={}
    for r,(fam,row) in enumerate(zip(pairs,pat)):
        for j,b in enumerate(fam):
            for i,ch in zip(bits(b),row):
                if ch!='-':
                    target[i]=S[(j+delta*r)%3] if ch=='m' else S[int(ch)]
    for i,ch in zip(bits(ff),fg):
        if ch!='-': target[i]=S[int(ch)]
    if not 2*d-14<=len(target)<=16 or max(Counter(target.values()).values())>4:
        return ('invalid setup',)
    own={i:b for b in W for i in bits(b)}
    gi={i:r for r,g in enumerate(groups) for i in bits(g)}
    pref=[[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    gps=[]
    for p in permutations(range(3)):
        if cyc and p[1]!=(p[0]+1)%3: continue
        gp=list(range(len(groups)))
        for j in range(3):
            for a,b in zip(units[j],units[p[j]]): gp[a]=b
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
    def new():
        nonlocal top
        top+=1
        return top
    def color(z):
        z=canon(z)
        if z not in ids: ids[z]=new()
        return ids[z]
    def fix(v,c):
        if pin.get(v,c)!=c: raise ValueError('clash')
        pin[v]=c
    def transfer(V,d,k,b):
        return tuple(d^k if c==d else b|k if c==b else c for c in V)
    def state(z,V):
        fix(color(z),0)
        for b in V:
            for a in subs(b): fix(color(z^a),int(a==b))
            for i in own: color(z^b^i)
    @lru_cache(None)
    def lost(hs):
        v=new()
        cl.extend([[-v,-a] for a in hs])
        cl.append([v,*hs]); return v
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
                m=new(); H={}; proper=set()
                for b in V:
                    if b==donor: continue
                    hs=set()
                    for a in subs(b):
                        hv=color(y^a); hs.add(hv)
                        if a!=b: proper.add(hv)
                    l=H[b]=lost(tuple(sorted(hs))); cols[b].append(l)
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
            if not ok: return ('degree clash',)
            if len(ok)==1:
                b,=ok; fix(v,b)
                for a,w in ns.items():
                    if a not in pin and w>cap[b]: fix(a,b)
        rem=[]
        for clause in cl:
            if any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause): continue
            ls=[a for a in clause if abs(a) not in pin]
            if not ls: return ('clause clash',)
            if len(ls)==1: fix(abs(ls[0]),int(ls[0]>0))
            else: rem.append(ls)
        cl=rem
        for ls,k in cards:
            left=k-sum(pin.get(a,0) for a in ls)
            if left<0: return ('capacity clash',)
            for a,w in Counter(ls).items():
                if a not in pin and w>left: fix(a,0)
        if len(pin)==before: break
    cnf=cl[:]
    @lru_cache(None)
    def bdd(items,k):
        if k<0: return False
        if sum(w for _,w in items)<=k: return True
        a,w=items[0]; r=new()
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
        sol.conf_budget(budget); ok=sol.solve_limited()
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
                assert L; cap.update(L)
                if z==0 and donor.bit_count()==2:
                    assert (k in target)==(len(L)==1)
                    if k in target: assert L==[target[k]]
                if len(L)==1:
                    b,=L; assert b.bit_count()<donor.bit_count()
                    check(y,transfer(V,donor,k,b))
                    unique[bool(z),donor.bit_count()]+=1
                    if z and donor.bit_count()==2: pairs.add((z,k))
        assert all(cap[b]<=5-b.bit_count() for b in V)
    peak=max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr)) for v,ns in adj.items())
    assert peak<=5
    dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr]) for z,v in sorted(ids.items()))).hexdigest()
    return ('checked',len(ids),sum(osize(z) for z in ids),peak,len(target),len(pairs),
            sum(i<k and (k,i) in pairs for i,k in pairs),sorted(unique.items()),dig)

for d in (10,13):
    pats=([(False,('01','--','--'),'--'),(True,('mm','3-','--'),'--'),
           (False,('01','2-','--'),'33'),(True,('mm','m-','--'),'33'),
           (True,('mm','m3','--'),'--')] if d==10 else
          [(True,('mm','mm','3-','--'),'--'),(True,('mm','mm','--','--'),'33'),
           (False,('01','23','--','--'),'--'),(True,('mm','m3','m-','--'),'--'),
           (False,('01','2-','3-','--'),'12')])
    start=monotonic(); outcomes=Counter(); found=False
    for cy,delta in [(False,0),(True,1)]:
        for trip,quad in [([[3],[3],[3],[1,1,1]],[2,2]),([[3],[2,1]],[3,1]),
                          ([[2,1]],[2,1,1]),([[3]],[1,1,1,1])]:
            for mobile,pat,fg in pats:
                args=(d,mobile,pat,fg,trip,quad,cy,delta,22000)
                try: ans=run(*args)
                except ValueError as ex: ans=(str(ex),)
                outcomes[ans[0]]+=1
                if ans[0]=='checked':
                    print(args,ans,flush=True); found=True; break
                if monotonic()-start>110: break
            if found or monotonic()-start>110: break
        if found or monotonic()-start>110: break
    print(d,dict(outcomes),round(monotonic()-start,2),flush=True)
```
