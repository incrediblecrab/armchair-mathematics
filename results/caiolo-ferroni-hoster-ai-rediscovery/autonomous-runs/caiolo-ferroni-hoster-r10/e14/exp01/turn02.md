```python
from pathlib import Path
w = next(Path(".").glob("cj73_*/crossjoin.py")).parent
extra = r'''
from itertools import permutations

def cutdata(n,key):
    lines,planes,cover,da,db,selected = deletion(n,key)
    xs = sorted((1<<i)|(1<<j) for i in range(3) for j in range(3,6))
    assert set(xs)<=lines
    R = cover[0]&cover[1]
    gp = sum(1<<(6+i) for i,d in enumerate(selected) if d>=6)
    byp = {p:{l for l in lines if l&p==l} for p in planes}
    byline = {l:{p for p in planes if l&p==l} for l in lines}
    group = []
    sel = {d:i+6 for i,d in enumerate(selected)}
    for pi,pj,swap in product(permutations(range(3)),permutations(range(3)),range(2)):
        ti,tj = (db,da) if swap else (da,db)
        mapping = list(zip(da,[ti[i] for i in pi]))+list(zip(db,[tj[j] for j in pj]))
        dm = dict(mapping)
        if any(dm[a]!=b for a,b in mapping) or len(set(dm.values()))!=len(dm): continue
        if any((a in sel)!=(b in sel) for a,b in mapping): continue
        perm = [3*swap+i for i in pi]+[3*(1-swap)+j for j in pj]+[sel[dm.get(d,d)] for d in selected]
        def move(f):
            v=0
            while f:
                bit=f&-f; f-=bit; v|=1<<perm[bit.bit_length()-1]
            return v
        mp = {f:move(f) for f in planes|lines}
        assert set(mp[p] for p in planes)==planes and set(mp[l] for l in lines)==lines
        group.append(mp)
    return lines,planes,cover,xs,gp,byp,byline,group

def enumerate_cuts(n,key,data):
    lines,planes,cover,xs,gp,byp,byline,group=data
    seen = set()
    for k in range(1,4):
        for L in combinations(xs,k):
            if any(u&v or not(byline[u]&byline[v]) for u,v in combinations(L,2)): continue
            images = [tuple(sorted(mp[l] for l in L)) for mp in group]
            if min(images)!=L: continue
            stab = [mp for mp,im in zip(group,images) if im==L]
            K=set(L)
            forced=set.union(*(byline[l] for l in L))
            if forced.intersection(cover): continue
            if any(p&l not in (0,l) for l in L for p in forced): continue
            used=set()
            for p in forced:
                res=byp[p]-K
                if res&used: break
                used.update(res)
            else:
                pool={p for p in planes-forced-set(cover) if not(byp[p]&used) and all(not(p&l) for l in L)}
                assert all(any(l in byp[p] for l in xs) for p in pool)
                def signature(Y):
                    fixed=[]; classes={}
                    for p in Y:
                        q=p&gp
                        if q:
                            assert q.bit_count()==1
                            classes.setdefault(q,[]).append(p^q)
                        else: fixed.append(p)
                    return tuple(sorted(fixed)),tuple(sorted(tuple(sorted(s)) for s in classes.values()))
                def visit(i,pool,Y,seenq):
                    if i==len(xs):
                        tag=(L,min(signature(mp[p] for p in Y) for mp in stab))
                        if tag not in seen:
                            seen.add(tag)
                            yield L,Y
                        return
                    opts={p for p in pool if xs[i] in byp[p]}
                    yield from visit(i+1,pool-opts,Y,seenq)
                    fresh=gp&~seenq; first=fresh&-fresh
                    for p in sorted(opts):
                        q=gp&p
                        if q and not(q&seenq) and q!=first: continue
                        yield from visit(i+1,{f for f in pool if not(byp[f]&byp[p])},Y+(p,),seenq|q)
                yield from visit(0,pool,(),0)

def extension(n,data,L,Y):
    lines,planes,cover,xs,gp,byp,byline,group=data
    e=1<<n
    cp=set(Y).union(*(byline[l] for l in L))
    cl=set(L)
    # The rank rule on F+e: it is a new flat of rank rk(F)+1
    # precisely when F is outside C and no upper cover of F is in C.
    ls={l|(e if l in cl else 0) for l in lines}
    ls.update(e|(1<<i) for i in range(n) if not any(l>>i&1 for l in L))
    ps={p|(e if p in cp else 0) for p in planes}
    ps.update(e|l for l in lines if not(byline[l]&cp))
    return ls,ps

def covered(n,ps):
    full=(1<<n)-1
    big=[p for p in ps if 2*p.bit_count()>=n]
    return any(p|q==full for p in big for q in ps if q!=p)

def sample_run(n,key):
    data=cutdata(n,key)
    hist=Counter(); gs={}; extrema={}; excluded=0
    for L,Y in enumerate_cuts(n,key,data):
        ls,ps=extension(n,data,L,Y)
        if covered(n+1,ps): excluded+=1; continue
        hist[len(L),len(Y)]+=1
        g=polynomial(n+1,ls,ps)
        vs=gs.setdefault(g,None)
        if vs is None: gs[g]=vs=margins(n+1,g)
        idx=min(range(len(vs)),key=vs.__getitem__)
        item=(vs[idx],idx,L,Y,g)
        if len(L) not in extrema or item<extrema[len(L)]: extrema[len(L)]=item
    return hist,len(gs),extrema,excluded
'''
with (w/"crossjoin.py").open("a") as f: f.write(extra)
exec((w/"crossjoin.py").read_text())
for n in (13,17,21):
    for key in ((3,3,0,0),(2,2,1,1),(1,1,2,2)):
        hist,ng,ex,sk=sample_run(n,key)
        print(n,key,"cut orbits by (#joins,#extra planes)",sorted(hist.items()),
              "distinct Gamma",ng,"covered",sk,flush=True)
        for k,(ratio,i,L,Y,g) in sorted(ex.items()):
            print(" joins",k,"weakest",str(ratio),"cut",str(separators(n+1)[i]),
                  "minimal flat masks",L,Y,"Gamma",g,flush=True)
```

