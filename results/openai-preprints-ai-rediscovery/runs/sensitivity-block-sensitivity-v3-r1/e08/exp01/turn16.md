```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        a=x&-x
        yield a
        x-=a

@lru_cache(None)
def subs(x):
    a=x; out=[]
    while a:
        out.append(a)
        a=(a-1)&x
    return tuple(out)

def test(profile,seconds):
    # Strengthen the radius-two test: at EVERY reached tight packing
    # (including unique transfers by larger donors), look for a cheaper
    # 26-packing obtained by replacing two blocks by two other blocks.
    d,e,h,t=profile
    W=[]; groups=[]; units=[[],[],[]]; mobile=[]; n=0
    def block(parts):
        nonlocal n
        b=0; gs=[]
        for s in parts:
            m=((1<<s)-1)<<n; n+=s; b|=m
            gs.append(len(groups)); groups.append(m)
        W.append(b)
        return b,gs
    def fam(parts):
        bs=[]
        for j in range(3):
            b,gs=block(parts); units[j]+=gs; bs.append(b)
        return bs
    S=fam([1])+[block([1])[0]]
    pat=('mm','f-','--') if d<12 else ('mm','mm','f-','--')
    target={}
    for row in pat:
        for j,b in enumerate(fam([2] if row[0]==row[1] else [1,1])):
            for i,ch in zip(bits(b),row):
                if ch!='-': target[i]=S[3 if ch=='f' else j]
    for _ in range(d%3): block([1,1])
    for s,r in ((3,e),(4,h),(5,t)):
        for j in range(r//3):
            fam([1,1,1] if d==10 and s==3 and j==3 else
                [2,2] if s==4 else [s])
        for _ in range(r%3):
            _,gs=block([1]*s); mobile.append(gs[:3])
    own={i:b for b in W for i in bits(b)}
    assert len(own)==n==60 and len(W)==26
    gi={i:r for r,g in enumerate(groups) for i in bits(g)}
    pref=[[sum(list(bits(m))[:a]) for a in range(m.bit_count()+1)] for m in groups]
    gps=[]
    for p in permutations(range(3)):
        gp=list(range(len(groups)))
        for j in range(3):
            for a,b in zip(units[j],units[p[j]]): gp[a]=b
            for gs in mobile: gp[gs[j]]=gs[p[j]]
        gps.append(gp)
    @lru_cache(None)
    def canon(z):
        cnt=Counter(gi[i] for i in bits(z))
        return min(sum(pref[p[k]][a] for k,a in cnt.items()) for p in gps)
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
        assert pin.get(v,c)==c
        pin[v]=c
    def move(V,D,k,L):
        return tuple(D^k if b==D else L|k if b==L else b for b in V)
    def state(z,V):
        fix(color(z),0)
        for b in V:
            for a in subs(b): fix(color(z^a),int(a==b))
            for i in own: color(z^b^i)
    @lru_cache(None)
    def lost(hs):
        v=new(); cl.extend([[-v,-a] for a in hs]); cl.append([v,*hs]); return v
    W=tuple(W)
    state(0,W)
    first={}
    for i,b in target.items():
        if canon(i) in first: continue
        V=move(W,own[i],i,b); first[canon(i)]=(i,V); state(i,V)
    states=[(0,W)]+list(first.values())
    rows=[]
    for z,V in states:
        cols={b:[] for b in V}
        for D in V:
            if D.bit_count()==1: continue
            for k in bits(D):
                y=z^k; m=new(); H={}; proper=set()
                for b in V:
                    if b==D: continue
                    hs=set()
                    for a in subs(b):
                        hv=color(y^a); hs.add(hv)
                        if a!=b: proper.add(hv)
                    l=H[b]=lost(tuple(sorted(hs))); cols[b].append(l)
                rows.append((y,V,D,k,H))
                cl.extend([[m,-v] for v in proper]); cl.append(list(H.values()))
                for b,l in H.items():
                    cl.append([-m]+[v for c,v in H.items() if c!=b])
                    if b.bit_count()>=D.bit_count(): cl.append([m,-l])
                if z==0 and D.bit_count()==2:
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
            assert ok
            if len(ok)==1:
                b,=ok; fix(v,b)
                for a,w in ns.items():
                    if a not in pin and w>cap[b]: fix(a,b)
        rem=[]
        for clause in cl:
            if any(abs(a) in pin and pin[abs(a)]==(a>0) for a in clause): continue
            ls=[a for a in clause if abs(a) not in pin]
            assert ls
            if len(ls)==1: fix(abs(ls[0]),int(ls[0]>0))
            else: rem.append(ls)
        cl=rem
        for ls,k in cards:
            left=k-sum(pin.get(a,0) for a in ls)
            assert left>=0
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

    # Expand the exact orbit domain once. The separation oracle uses
    # ordinary bit masks and never assigns a color to a point outside it.
    domain=set()
    for z,V in [(0,W)]+[(i,move(W,own[i],i,b)) for i,b in target.items()]:
        domain.add(z)
        for b in V:
            for a in subs(b): domain.add(z^a)
            for i in own: domain.add(z^b^i)
        for D in V:
            if D.bit_count()>1:
                for k in bits(D):
                    for b in V:
                        if b!=D:
                            for a in subs(b): domain.add(z^k^a)
    actual={z:ids[canon(z)] for z in domain}
    assert set(actual.values())==set(ids.values())
    @lru_cache(None)
    def mixed(U,V):
        return tuple(a|b for a in subs(U)[1:] for b in subs(V)[1:])
    def cuts(model):
        def val(z): return actual[z] in model
        seen=set(); charts=list(states); found=set()
        for y,V,D,k,H in rows:
            L=[b for b,l in H.items() if l in model]
            assert L
            if len(L)==1: charts.append((y,move(V,D,k,L[0])))
        for z,V in charts:
            key=(z,tuple(sorted(V)))
            if key in seen: continue
            seen.add(key)
            assert not val(z)
            assert all(val(z^a)==(a==b) for b in V for a in subs(b))
            for U,B in combinations(V,2):
                size=(U|B).bit_count()
                if min(U.bit_count(),B.bit_count())<2 or size<5: continue
                atrue=[a for a in mixed(U,B) if actual.get(z^a) in model]
                for a,b in combinations(atrue,2):
                    if a&b or (a|b).bit_count()>=size: continue
                    Z=[c for c in V if c!=U and c!=B]+[a,b]
                    assert len(Z)==26 and sum(c.bit_count() for c in Z)<60
                    assert sum(Z)==__import__('functools').reduce(int.__or__,Z)
                    assert all(val(z^c) for c in Z)
                    # Globally valid under Floor: independent of which
                    # exchange paths happened to discover these 26 blocks.
                    found.add(tuple(sorted({actual[z],*(-actual[z^c] for c in Z)})))
        return seen,found
    start=monotonic(); nc=0
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        for r in range(35):
            sol.conf_budget(30000)
            ok=sol.solve_limited()
            if ok is not True:
                return ('fixed ansatz UNSAT' if ok is False else 'conflict cutoff',len(domain),r,nc)
            model=set(sol.get_model())
            assert all(sum(w for a,w in ns.items() if (a in model)!=(v in model))<=5
                       for v,ns in adj.items())
            charts,bad=cuts(model)
            if not bad:
                dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in model])
                                for z,v in sorted(ids.items()))).hexdigest()
                return ('two-block floor checked',len(domain),len(charts),r,nc,dig)
            for clause in sorted(bad): sol.add_clause(clause)
            nc+=len(bad)
            if monotonic()-start>seconds: return ('time cutoff',len(domain),r+1,nc)
    return ('round cutoff',len(domain),35,nc)

for p in [(10,12,0,0),(11,10,1,0),(12,8,2,0),(12,9,0,1),(13,6,3,0),(13,7,1,1)]:
    tick=monotonic()
    print(p,test(p,24),round(monotonic()-tick,2),flush=True)
```
