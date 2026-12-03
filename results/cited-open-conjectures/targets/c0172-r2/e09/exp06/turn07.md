```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import reduce, lru_cache
from operator import or_, and_
from time import monotonic
from pysat.solvers import Solver

def mask(xs): return sum(1 << x for x in xs)
def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x-=b
def tri(*x): return tuple(sorted(x))
def edge(a,b): return (a,b) if a<b else (b,a)

F14=[(0,1,2),(0,1,7),(0,2,3),(0,3,4),(0,4,5),(0,5,6),(0,6,7),
     (1,2,8),(1,7,9),(1,8,9),(2,3,11),(2,8,10),(2,10,11),(3,4,11),
     (4,5,12),(4,11,12),(5,6,12),(6,7,13),(6,10,12),(6,10,13),
     (7,9,13),(8,9,13),(8,10,13),(10,11,12)]
maps=[list(range(14)),[1,0,2]+list(range(14,25)),[0,18,1]+list(range(25,36))]
F=[(0,1,7),(0,1,25)]
for i,m in enumerate(maps):
    omit={(0,1,2),(0,1,7) if i<2 else (0,2,3)}
    F.extend(tri(*(m[v] for v in f)) for f in F14 if f not in omit)
F.sort()
V=range(36); ALL=(1<<36)-1; FULL=(1<<68)-1
D=[m[9] for m in maps]
other=[m[v] for m in maps for v in (3,5)]
FM=list(map(mask,F))
INC=[mask(j for j,f in enumerate(F) if v in f) for v in V]
E=defaultdict(list)
for j,f in enumerate(F):
    for e in combinations(f,2): E[e].append(j)
assert len(E)==102 and all(len(js)==2 for js in E.values())

# Coherent facial orientations give the open wedge to the left of each
# possible boundary turn. Tree-edge parity reconstructs the whole side.
orient={0:F[0]}; walk=[0]; parent={}; rot=[{} for v in V]
for j in walk:
    f=orient[j]
    for a,v,w in zip(f,f[1:]+f[:1],f[2:]+f[:2]):
        rot[v][a]=(w,j)
        e=edge(a,v); s,t=E[e]; k=s if t==j else t
        z=next(z for z in F[k] if z not in e)
        if k not in orient:
            orient[k]=(v,a,z); parent[k]=(j,e); walk.append(k)
        else:
            g=orient[k]
            assert (v,a) in zip(g,g[1:]+g[:1])
sub=[1<<j for j in range(68)]; X={e:0 for e in E}
for j in reversed(walk[1:]):
    k,e=parent[j]; X[e]=sub[j]; sub[k]|=sub[j]
wedge={}
for v in V:
    for a in rot[v]:
        w=a; side=0
        while True:
            w,j=rot[v][w]; side|=1<<j
            if w==a: break
            wedge[a,v,w]=side
        assert side==INC[v]

def disks(loss):
    # One orientation per opened side, rooted at block one's v9. The
    # prescribed lost neighbor determines BOTH directed edges at each tip.
    forward={}; back={}; fo=fk=0; tips=[]
    for d,m,ell in zip(D,maps,loss):
        w=m[ell]; p=next(x for x,(y,_) in rot[d].items() if y==w); q=rot[d][w][0]
        tips.append((p,d,q)); s=wedge[p,d,q]
        assert s==mask(E[edge(d,w)])
        fo|=s; fk|=INC[d]^s
        for a,b in [(p,d),(d,q)]:
            if forward.get(a,b)!=b or back.get(b,a)!=a: return
            forward[a]=b; back[b]=a
    if fo&fk: return
    steps=defaultdict(list)
    for (p,v,q),s in wedge.items():
        if s&fk or (INC[v]^s)&fo: continue
        if back.get(v,p)!=p or forward.get(v,q)!=q or back.get(q,v)!=v: continue
        steps[p,v].append((q,1<<q,X[edge(v,q)]))
    p0,d0,q0=tips[0]
    target=mask(D); anchor=fo&-fo
    def dfs(p,v,vis,dx):
        for q,b,y in steps[p,v]:
            if q==d0:
                if v==p0 and vis&target==target:
                    h=dx^y
                    if not h&anchor: h^=FULL
                    assert (h&fo)==fo and not h&fk
                    yield h
            elif not vis&b:
                yield from dfs(v,q,vis|b,dx^y)
    yield from dfs(d0,q0,(1<<d0)|(1<<q0),X[edge(d0,q0)])

@lru_cache(None)
def nb(v,lost_faces):
    return reduce(or_,(FM[j] for j in bits(INC[v]&~lost_faces)),0)&~(1<<v)

base=[]
for v in V:
    xs=[4*v+c+1 for c in range(4)]
    base.append(xs)
    base.extend([-a,-b] for a,b in combinations(xs,2))
    for c in (1,2,3):
        base.append([-(4*v+c+1)]+[4*w+c for w in range(v)])
R=145
for j,f in enumerate(F):
    for v,w in combinations(f,2):
        for c in range(4):
            base.append([-(R+j),-(4*v+c+1),-(4*w+c+1)])
solver=Solver(name="g4",bootstrap_with=base)
sels={}; tags={}
def sel(v,n):
    if (v,n) not in sels:
        l=213+len(sels); sels[v,n]=l; tags[l]=(v,n)
        for p in combinations(range(4),min(3,n.bit_count())-1):
            solver.add_clause([-l]+[4*w+c+1 for w in bits(n) for c in range(4) if c not in p])
    return sels[v,n]

def negative(h,marks):
    import base64,zlib
    adj=[set(bits(nb(v,h&INC[v]))) for v in V]
    for j in bits(marks):
        g=len(adj); adj.append(set(F[j]))
        for v in F[j]: adj[v].add(g)
    cnf=[]
    for v,ns in enumerate(adj):
        xx=[4*v+c+1 for c in range(4)]
        cnf.append(xx)
        cnf.extend([-a,-b] for a,b in combinations(xx,2))
        if ns:
            for p in combinations(range(4),min(3,len(ns))-1):
                cnf.append([4*w+c+1 for w in sorted(ns) for c in range(4) if c not in p])
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        drup='\n'.join(s.get_proof())+'\n'
    print("UNRESTRICTED UNSAT hole",list(bits(h)),"guards",list(bits(marks)),
          "DRUP(zlib/base85)",base64.b85encode(zlib.compress(drup.encode())).decode(),flush=True)
    raise SystemExit

ops=Counter()
def certify(hs):
    ff=FULL^reduce(and_,hs)
    raw=[{nb(v,k) for k in {h&i for h in hs}}-{0} for v,i in enumerate(INC)]
    req=[]
    for v,S in enumerate(raw):
        keep=[]
        for n in sorted(S,key=int.bit_count):
            if not any(not m&~n and min(3,m.bit_count())>=min(3,n.bit_count()) for m in keep):
                keep.append(n)
        req.append([sel(v,n) for n in keep])
    stack=[(ff,ALL)]; seen=set(); cert=[]
    while stack:
        r,t=stack.pop()
        if (r,t) in seen: continue
        seen.add((r,t))
        if len(hs)>1 and len(seen)>45: return False,[]
        if any(not (br&r or bt&t) for br,bt in cert): continue
        if solver.solve(assumptions=[R+j for j in bits(r)]+[l for v in bits(t) for l in req[v]]):
            ops['sat']+=1
            vals=set(solver.get_model())
            co=tuple(next(c for c in range(4) if 4*v+c+1 in vals) for v in V)
            cm=[mask(v for v in V if co[v]==c) for c in range(4)]
            br=mask(j for j in bits(ff) if len({co[v] for v in F[j]})!=3)
            bt=mask(v for v in V if any(sum(bool(n&s) for s in cm)<min(3,n.bit_count()) for n in raw[v]))
            assert not (br&r or bt&t)
            cert.append((br,bt))
            continue
        ops['unsat']+=1
        core=solver.get_core()
        cf=mask(l-R for l in core if l<213)
        cv=mask(set(tags[l][0] for l in core if l>=213))
        opts=[((INC[v]&cf).bit_count(),(INC[v]&r).bit_count(),0,v) for v in bits(cv) if INC[v]&cf]
        opts.extend(((FM[j]&cv).bit_count(),(FM[j]&t).bit_count(),1,j) for j in bits(cf) if FM[j]&cv)
        if not opts:
            if len(hs)==1: negative(hs[0],cf)
            return False,core
        _,_,kind,x=max(opts)
        if kind: stack.extend([(r&~(1<<x),t),(r,t&~FM[x])])
        else: stack.extend([(r&~INC[x],t),(r,t&~(1<<x))])
    with Solver(name='m22') as s:
        for j in bits(ff):
            for v in F[j]: s.add_clause([-(j+1),-(69+v)])
        for br,bt in cert: s.add_clause([j+1 for j in bits(br)]+[69+v for v in bits(bt)])
        assert not s.solve()
    return True,len(cert)

start=monotonic(); deadline=start+245
stats=Counter(); pairs=0; completed=[]; hist=Counter(); batch_hist=Counter()
def prove_groups(groups,loss):
    global pairs
    todo=list(groups.values())
    while todo and monotonic()<deadline:
        hs=todo.pop(); ok,ans=certify(hs)
        if ok:
            batch_hist[ans]+=1
            for h in hs:
                ds=tuple(nb(v,h&INC[v]).bit_count() for v in other)
                kind=('six protected' if min(ds)==4 else
                      'all nine reduced' if min(ds)==max(ds)==3 else
                      'other six mixed 3 and 4' if min(ds)>=3 else 'other degree below 3')
                stats[kind]+=1
                hist[h.bit_count()]+=1; pairs+=1<<(68-h.bit_count())
            continue
        best=0; chosen=None
        for l in ans:
            if l<213:
                i=1<<(l-R); ss=[h for h in hs if not h&i]
            else:
                v,n=tags[l]; i=INC[v]; ss=[h for h in hs if nb(v,h&i)==n]
            bal=min(len(ss),len(hs)-len(ss))
            if bal>best: best=bal; chosen=ss
        if best:
            S=set(chosen); todo.extend([chosen,[h for h in hs if h not in S]])
        else:
            mid=len(hs)//2; todo.extend([hs[:mid],hs[mid:]])
    return not todo

# No restriction on the other six distinguished vertices: record their
# actual surviving degrees. Prioritize a v8 loss in as many blocks as possible.
losses=sorted(product((8,1,7,13),repeat=3),key=lambda l:(-l.count(8),l))
for loss in losses:
    if monotonic()>deadline: break
    groups=defaultdict(list); buffered=0; generated=0; smallest=None
    before=stats.copy()
    for h in disks(loss):
        if monotonic()>deadline: break
        for m in maps: assert nb(m[9],h&INC[m[9]])==nb(m[9],0)^(1<<m[loss[maps.index(m)]])
        key=tuple(nb(v,h&i) for v,i in zip(other,[INC[x] for x in other]))
        groups[key].append(h)
        if smallest is None or h.bit_count()<smallest.bit_count(): smallest=h
        generated+=1; buffered+=1
        if buffered==32768:
            if not prove_groups(groups,loss): break
            groups.clear(); buffered=0
    else:
        if prove_groups(groups,loss):
            completed.append((loss,generated))
            if loss==(8,8,8) or len(completed) in (10,37,64):
                print("signature",loss,"complete",generated,"category counts",dict(stats-before),
                      "minimum hole",None if smallest is None else list(bits(smallest)),
                      "elapsed",round(monotonic()-start,1),flush=True)
            continue
    print("partial signature",loss,"generated",generated,"certified",sum((stats-before).values()),flush=True)
    break
solver.delete()
print("completed loss signatures",completed)
print("certified disks",sum(stats.values()),"categories",dict(stats),"disk-marking pairs",pairs,
      "sizes",sorted(hist.items()),"batch cover sizes",sorted(batch_hist.items()),
      "calls",dict(ops),"seconds",round(monotonic()-start,1))
```
