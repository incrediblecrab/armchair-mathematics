```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from operator import and_, or_
from time import monotonic
from pysat.solvers import Solver

def mask(xs): return sum(1<<x for x in xs)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def edge(u,v): return (u,v) if u<v else (v,u)
def tri(*x): return tuple(sorted(x))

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
D=sorted(m[v] for m in maps for v in (3,5,9))
E=defaultdict(list)
FM=list(map(mask,F))
for j,f in enumerate(F):
    for e in combinations(f,2): E[e].append(j)
V=range(36); ALL=(1<<36)-1; FULL=(1<<68)-1
INC=[mask(j for j,f in enumerate(F) if v in f) for v in V]
N=[set() for v in V]; dual=[[] for f in F]
for (u,v),(j,k) in E.items():
    N[u].add(v); N[v].add(u)
    dual[j].append((k,(u,v))); dual[k].append((j,(u,v)))
assert len(E)==102 and len(set(F))==68

# XOR these subtree masks along a primal cycle to obtain the side not
# containing face zero: membership toggles at each crossed tree edge.
parent={0:(None,None)}; walk=[0]
for j in walk:
    for k,e in dual[j]:
        if k not in parent: parent[k]=(j,e); walk.append(k)
assert len(walk)==68
sub=[1<<j for j in range(68)]; X={e:0 for e in E}
for j in reversed(walk[1:]):
    k,e=parent[j]; X[e]=sub[j]; sub[k]|=sub[j]
opts=[]
for d in D:
    opts.append([p for p in combinations(sorted(N[d]),2) if tri(d,*p) not in F])
assert all(len(p)==2 for p in opts)

def cycles(choice):
    # At every reduced degree-four vertex the boundary must go straight
    # through its link. Contract all resulting mandatory paths.
    req=[[] for v in V]
    for d,(a,b) in zip(D,choice):
        for v in (a,b):
            req[d].append(v); req[v].append(d)
    if any(len(s)>2 for s in req): return
    used=set(); paths=[]
    for a in V:
        if len(req[a])!=1 or a in used: continue
        p=[a]; used.add(a)
        while True:
            z=next((v for v in req[p[-1]] if v not in used),None)
            if z is None: break
            used.add(z); p.append(z)
        paths.append(p)
    rem={v for v in V if req[v]}-used
    if rem:
        if paths: return
        i=min(rem); prev=-1; cur=i; h=0; cnt=0
        while True:
            w=next(w for w in req[cur] if w!=prev)
            h^=X[edge(cur,w)]; cnt+=1; prev,cur=cur,w
            if cur==i: break
        if cnt==len(rem): yield h
        return
    must=(1<<len(paths))-1
    paths.extend([v] for v in V if v not in used)
    enter={}
    for i,p in enumerate(paths):
        dx=0
        for u,v in zip(p,p[1:]): dx^=X[edge(u,v)]
        enter[p[0]]=(p[-1],1<<i,dx)
        enter[p[-1]]=(p[0],1<<i,dx)
    a=paths[0][0]
    steps={}
    for v in enter:
        steps[v]=[]
        for w in N[v]:
            if w not in enter: continue
            z,b,dx=enter[w]
            if b!=1: steps[v].append((z,b,dx^X[edge(v,w)]))
    def go(v,vis,h):
        if (vis&must)==must and a in N[v]:
            yield h^X[edge(v,a)]
        for w,b,dx in steps[v]:
            if not vis&b: yield from go(w,vis|b,h^dx)
    yield from go(paths[0][-1],1,enter[a][2])

t0=monotonic()
groups=defaultdict(list)
hist=Counter()
direction_hist=Counter()
for choice in product(*opts):
    count=0
    for h in cycles(choice):
        assert not h&1
        for side in (h,FULL^h):
            sig=tuple(side&INC[d] for d in D)
            groups[sig].append(side)
            hist[side.bit_count()]+=1
        count+=1
    direction_hist[count>0]+=1
print("straight-through assignments (empty/nonempty)",direction_hist,
      "oriented loss signatures",len(groups),"size histogram",sorted(hist.items()),
      "enumeration seconds",round(monotonic()-t0,2),flush=True)
assert all(hist[k]==v for k,v in [(23,8),(24,46),(25,198),(26,699),(27,2099)])
assert all(hist[k]==hist[68-k] for k in hist)
assert sum(map(len,groups.values()))==sum(len(set(hs)) for hs in groups.values())

@lru_cache(None)
def nb(v,opened):
    return reduce(or_,(FM[j] for j in bits(INC[v]&~opened)),0)&~(1<<v)
for sig in groups:
    for d,s in zip(D,sig):
        assert s.bit_count()==2 and nb(d,s).bit_count()==3
def implies(a,b):
    return not a&~b and min(3,a.bit_count())>=min(3,b.bit_count())

base=[]
R=145
for v in V:
    xs=[4*v+c+1 for c in range(4)]
    base.append(xs)
    base.extend([-a,-b] for a,b in combinations(xs,2))
    for c in (1,2,3):
        base.append([-(4*v+c+1)]+[4*w+c for w in range(v)])
for j,f in enumerate(F):
    for u,v in combinations(f,2):
        for c in range(4):
            base.append([-(R+j),-(4*u+c+1),-(4*v+c+1)])
solver=Solver(name="g4",bootstrap_with=base)
sels={}; tags={}
def sel(v,n):
    if (v,n) not in sels:
        l=213+len(sels); sels[v,n]=l; tags[l]=(v,n)
        for p in combinations(range(4),min(3,n.bit_count())-1):
            solver.add_clause([-l]+[4*w+c+1 for w in bits(n) for c in range(4) if c not in p])
    return sels[v,n]

def neg(h,marks):
    import base64,zlib
    adj=[set(bits(nb(v,h&INC[v]))) for v in V]
    for j in bits(marks):
        idx=len(adj); adj.append(set(F[j]))
        for v in F[j]: adj[v].add(idx)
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
    print("COUNTEREXAMPLE faces removed",list(bits(h)),"guard faces",list(bits(marks)),
          "DRUP(zlib/base85)",base64.b85encode(zlib.compress(drup.encode())).decode(),flush=True)
    raise SystemExit

ops=Counter()
def certify(hs):
    # Prove a stronger assertion shared by a batch. For each v, require
    # richness in EVERY neighborhood attainable in this batch if untouched.
    ff=FULL^reduce(and_,hs)
    raw=[{nb(v,k) for k in {h&i for h in hs}}-{0} for v,i in enumerate(INC)]
    req=[]
    for v,S in enumerate(raw):
        keep=[]
        for n in sorted(S,key=int.bit_count):
            if not any(implies(m,n) for m in keep): keep.append(n)
        req.append([sel(v,n) for n in keep])
    stack=[(ff,ALL)]; seen=set(); cert=[]
    while stack:
        r,t=stack.pop()
        if (r,t) in seen: continue
        seen.add((r,t))
        if len(hs)>1 and len(seen)>45: return False,[]
        if any(not (br&r or bt&t) for br,bt in cert): continue
        ass=[R+j for j in bits(r)]+[l for v in bits(t) for l in req[v]]
        if solver.solve(assumptions=ass):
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
        choices=[((INC[v]&cf).bit_count(),(INC[v]&r).bit_count(),0,v)
                 for v in bits(cv) if INC[v]&cf]
        choices.extend(((FM[j]&cv).bit_count(),(FM[j]&t).bit_count(),1,j)
                       for j in bits(cf) if FM[j]&cv)
        if not choices:
            if len(hs)==1: neg(hs[0],cf)
            return False,core
        _,_,kind,x=max(choices)
        if kind: stack.extend([(r&~(1<<x),t),(r,t&~FM[x])])
        else: stack.extend([(r&~INC[x],t),(r,t&~(1<<x))])
    if len(cert)==1: assert cert==[(0,0)]
    else:
        with Solver(name='m22') as s:
            for j in bits(ff):
                for v in F[j]: s.add_clause([-(j+1),-(69+v)])
            for br,bt in cert:
                s.add_clause([j+1 for j in bits(br)]+[69+v for v in bits(bt)])
            assert not s.solve()
    return True,len(cert)

covered=Counter(); batches=Counter()
seen_shapes=0; maximum=0
todo=sorted(groups.values(),key=len)
total=sum(hist.values())
while todo and monotonic()-t0<247:
    hs=todo.pop()
    ok,ans=certify(hs)
    if ok:
        seen_shapes+=len(hs); batches[ans]+=1
        covered.update(h.bit_count() for h in hs)
        maximum=max(maximum,len(hs))
        continue
    # Prefer a balanced split on a condition in the incompatible core;
    # neither child inherits any restriction on its permitted markings.
    best=0; chosen=None
    for l in ans:
        if l<213:
            i=1<<(l-R); sub=[h for h in hs if not h&i]
        else:
            v,n=tags[l]; i=INC[v]
            sub=[h for h in hs if nb(v,h&i)==n]
        bal=min(len(sub),len(hs)-len(sub))
        if bal>best: best=bal; chosen=sub
    if best:
        S=set(chosen); todo.extend([chosen,[h for h in hs if h not in S]])
    else:
        a=sorted(hs); mid=len(a)//2
        todo.extend([a[:mid],a[mid:]])
solver.delete()
print("certified disks",seen_shapes,"of",total,"cycles",total//2,
      "per-size certified",sorted(covered.items()),"all-marking pairs",
      sum(n*(1<<(68-k)) for k,n in covered.items()),"batch cover sizes",sorted(batches.items()),
      "largest certified batch",maximum,"calls",dict(ops),
      "elapsed",round(monotonic()-t0,2),flush=True)
```
