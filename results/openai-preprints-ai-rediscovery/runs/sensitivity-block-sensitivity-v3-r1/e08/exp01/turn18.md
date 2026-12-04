```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from time import monotonic
from hashlib import sha256
from base64 import b64encode
from zlib import compress
import numpy as np
from pysat.solvers import Solver

def bits(x):
    while x:
        i=x&-x
        yield i
        x-=i

@lru_cache(None)
def subs(x):
    out=[]
    a=x
    while a:
        out.append(a)
        a=(a-1)&x
    return tuple(out)

lut=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def pop(x):
    if hasattr(np,'bitwise_count'):
        return np.bitwise_count(x)
    return lut[x.view(np.uint8).reshape(-1,8)].sum(axis=1,dtype=np.uint16)

def test(profile,seconds):
    start=monotonic()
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
    allfirst=[(0,W)]+[(i,move(W,own[i],i,b)) for i,b in target.items()]
    for z,V in allfirst:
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
    az=np.fromiter(actual,np.uint64)
    av=np.fromiter(actual.values(),np.int32)
    @lru_cache(None)
    def near(z):
        r=az^np.uint64(z)
        which=pop(r)<5
        return r[which],av[which]
    def forbidden(z,V):
        masks=[np.uint64(sum(b for b in V if b.bit_count()==s)) for s in range(1,6)]
        r,v=near(z)
        which=(r&masks[0])==0
        r=r[which]; v=v[which]
        cost=sum((60//s)*pop(r&masks[s-1]) for s in range(2,6))
        return set(map(int,v[cost<60]))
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
    seen=set(); cache={}
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        for group in (states[:1],states[1:]):
            for z,V in group:
                for hv in sorted(forbidden(z,V)): sol.add_clause([-hv])
            sol.conf_budget(200000)
            ok=sol.solve_limited()
            if ok is not True: return ('initial solve',ok)
        for it in range(80):
            tr=set(sol.get_model()); add=0
            for y,V,D,k,H,m in rows:
                L=[b for b,l in H.items() if l in tr]
                if len(L)!=1: continue
                b,=L; assert m not in tr
                Z=move(V,D,k,b); key=(y,tuple(sorted(Z)))
                if key not in cache: cache[key]=forbidden(y,Z)
                if not cache[key].isdisjoint(tr):
                    assert (m,H[b]) not in seen
                    seen.add((m,H[b]))
                    for hv in sorted(cache[key]): sol.add_clause([m,-H[b],-hv])
                    add+=1
            if not add: break
            ok=None
            while ok is None and monotonic()-start<seconds:
                sol.conf_budget(90000)
                ok=sol.solve_limited()
            if ok is not True: return ('conditional solve',ok,it,len(seen))
        else: return ('round limit',)
    # From here on only the color bits are used, not solver auxiliary variables.
    order=sorted(ids)
    raw=np.packbits(np.array([ids[z] in tr for z in order],dtype=np.uint8),
                    bitorder='little').tobytes()
    decoded={z:bool(raw[j//8] & (1<<(j%8))) for j,z in enumerate(order)}
    col={z:decoded[canon(z)] for z in domain}
    peak=max(sum(col[w]!=b for i in own if (w:=z^i) in col) for z,b in col.items())
    assert peak<=5
    paths=set(); charts=set()
    for z,V in allfirst:
        charts.add((z,tuple(sorted(V)))); cap=Counter()
        for D in V:
            if D.bit_count()==1: continue
            for k in bits(D):
                y=z^k
                assert not col[y]
                L=[b for b in V if b!=D and not any(col[y^a] for a in subs(b))]
                assert L; cap.update(L)
                if not z and D.bit_count()==2:
                    assert (k in target)==(len(L)==1)
                    if k in target: assert L==[target[k]]
                if len(L)==1:
                    b,=L
                    assert b.bit_count()<D.bit_count()
                    charts.add((y,tuple(sorted(move(V,D,k,b)))))
                    if z and D.bit_count()==2: paths.add((z,k))
        assert all(cap[b]<=5-b.bit_count() for b in V)
    ones=np.array([z for z,b in col.items() if b],dtype=np.uint64)
    # Direct per-coordinate price check on the ordinary, unquotiented domain.
    for z,V in charts:
        assert not col[z]
        assert all(col[z^a]==(a==b) for b in V for a in subs(b))
        r=ones^np.uint64(z); r=r[pop(r)<5]
        cost=np.zeros(len(r),dtype=np.int16)
        for b in V: cost+=(60//b.bit_count())*pop(r&np.uint64(b)).astype(np.int16)
        assert np.all(cost>=60)
    diamonds=sum(i<k and (k,i) in paths for i,k in paths)
    return ('verified',len(order),len(domain),peak,len(charts),len(target),len(paths),diamonds,
            sha256(raw).hexdigest(),b64encode(compress(raw,9)).decode())

for p,secs in [((13,7,1,1),100),((10,12,0,0),17),((11,10,1,0),17),
               ((12,8,2,0),25),((12,9,0,1),19),((13,6,3,0),25)]:
    tick=monotonic()
    print(p,test(p,secs),round(monotonic()-tick,2),flush=True)
```
