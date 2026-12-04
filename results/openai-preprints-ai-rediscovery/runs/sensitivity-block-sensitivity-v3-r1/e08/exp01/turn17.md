```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

def bits(x):
    while x:
        i=x&-x
        yield i
        x-=i

@lru_cache(None)
def subs(x):
    a=x; out=[]
    while a:
        out.append(a)
        a=(a-1)&x
    return tuple(out)

def run(profile,seconds):
    # A sufficient certificate for the *entire* floor on the colored
    # domain at z: give each bit in B weight 1/|B|. Total weight is 26;
    # if every known sensitive block costs >=1, a disjoint 26-packing
    # must exhaust the weights, and hence cover all 60 bits.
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
            fam([1,1,1] if d==10 and s==3 and j==3 else [2,2] if s==4 else [s])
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
    W=tuple(W); state(0,W)
    first={}
    for i,b in target.items():
        if canon(i) in first: continue
        V=move(W,own[i],i,b); first[canon(i)]=(i,V); state(i,V)
    states=[(0,W)]+list(first.values()); rows=[]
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
                rows.append((y,V,D,k,H,m))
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
    def forbidden(z,V):
        masks=[sum(b for b in V if b.bit_count()==n) for n in range(1,6)]
        a,b,c,d,e=masks
        assert (a|b|c|d|e)==(1<<60)-1
        out=set()
        for w,hv in actual.items():
            r=w^z
            if r&a or r.bit_count()>=5: continue
            if 30*(r&b).bit_count()+20*(r&c).bit_count()+15*(r&d).bit_count()+12*(r&e).bit_count()<60:
                out.add(hv)
        return out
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
    tick=monotonic(); events=[]; seen=set(); cache={}
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        for label,charts in [('root',states[:1]),('first',states[1:])]:
            for z,V in charts:
                for hv in forbidden(z,V): sol.add_clause([-hv])
            sol.conf_budget(35000); ok=sol.solve_limited()
            events.append((label,ok))
            if ok is not True: return events
        for r in range(20):
            tr=set(sol.get_model()); add=0; active=set()
            for y,V,D,k,H,m in rows:
                L=[b for b,l in H.items() if l in tr]
                if len(L)!=1: continue
                b,=L; assert m not in tr and b.bit_count()<D.bit_count()
                Z=move(V,D,k,b); key=(y,tuple(sorted(Z)))
                active.add(key)
                if key not in cache: cache[key]=forbidden(y,Z)
                if not cache[key].isdisjoint(tr):
                    assert (m,H[b]) not in seen
                    seen.add((m,H[b]))
                    for hv in cache[key]: sol.add_clause([m,-H[b],-hv])
                    add+=1
            if not add:
                charts={(z,tuple(sorted(V))) for z,V in states}|active
                for z,V in charts:
                    assert forbidden(z,V).isdisjoint(tr)
                    assert actual[z] not in tr
                    assert all((actual[z^a] in tr)==(a==b) for b in V for a in subs(b))
                assert max(sum(w for a,w in ns.items() if (a in tr)!=(v in tr))
                           for v,ns in adj.items())<=5
                dig=sha256(b''.join(z.to_bytes(8,'little')+bytes([v in tr])
                                    for z,v in sorted(ids.items()))).hexdigest()
                events.append(('all reached charts',len(domain),len(charts),r,len(seen),dig))
                return events
            sol.conf_budget(30000); ok=sol.solve_limited()
            if ok is not True or monotonic()-tick>seconds:
                events.append(('conditional uniform prices',ok,r+1,len(seen)))
                return events
    return events+[('round cutoff',)]

for p in [(10,12,0,0),(11,10,1,0),(12,8,2,0),(12,9,0,1),(13,6,3,0),(13,7,1,1)]:
    tick=monotonic()
    print(p,run(p,26),round(monotonic()-tick,2),flush=True)
```
