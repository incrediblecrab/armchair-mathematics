```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

def mask(xs): return sum(1 << x for x in xs)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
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
FM=list(map(mask,F))
FULL=(1<<68)-1
INC=[mask(j for j,f in enumerate(F) if v in f) for v in range(36)]
E=defaultdict(list)
for j,f in enumerate(F):
    for e in combinations(f,2): E[e].append(j)
assert len(E)==102 and all(len(js)==2 for js in E.values())
NB=[0]*36
DU=[0]*68
for (u,v),(j,k) in E.items():
    NB[u]|=1<<v; NB[v]|=1<<u
    DU[j]|=1<<k; DU[k]|=1<<j
assert all(INC[v].bit_count()==NB[v].bit_count()==4 for v in D)
assert all(sum(v in D for v in f)<=1 for f in F)

def comps(s):
    out=[]
    while s:
        fringe=s&-s; seen=fringe
        while fringe:
            nn=0
            for j in bits(fringe): nn|=DU[j]
            fringe=nn&s&~seen
            seen|=fringe
        out.append(seen); s^=seen
    return out

# h_j selects an opened face. Each boundary edge is the XOR of its
# two incident h's. A simple boundary has at most two such edges at v.
geo=[]
bd=[[] for _ in NB]
top=68
for (u,v),(j,k) in E.items():
    j+=1; k+=1; top+=1; b=top
    geo.extend([[-j,-k,-b],[j,k,-b],[-j,k,b],[j,-k,b]])
    bd[u].append(b); bd[v].append(b)
for ls in bd:
    c=CardEnc.atmost(ls,2,top_id=top,encoding=EncType.seqcounter)
    top=max(top,c.nv); geo.extend(c.clauses)
# At a distinguished vertex exactly two consecutive incident triangles
# must be opened. Equivalently, the bits at opposite faces differ.
for v in D:
    for j,k in combinations(bits(INC[v]),2):
        if not (DU[j]>>k)&1:
            geo.extend([[j+1,k+1],[-j-1,-k-1]])

def hole_info(h):
    n=NB.copy(); boundary=defaultdict(set)
    for (v,w),(i,j) in E.items():
        a,b=h>>i&1,h>>j&1
        if a and b: n[v]^=1<<w; n[w]^=1<<v
        elif a!=b: boundary[v].add(w); boundary[w].add(v)
    assert boundary and all(len(ns)==2 for ns in boundary.values())
    start=next(iter(boundary)); seen={start}; todo=[start]
    while todo:
        for w in boundary[todo.pop()]:
            if w not in seen: seen.add(w); todo.append(w)
    assert seen==set(boundary)
    alive=mask(v for v,ns in enumerate(n) if ns)
    assert alive.bit_count()-sum(ns.bit_count() for ns in n)//2+(68-h.bit_count())==1
    assert all(n[v].bit_count()==3 and (NB[v]^n[v]).bit_count()==1 for v in D)
    return n,alive,len(boundary)

R,G=145,213
base=[]
for v in range(36):
    xx=[4*v+c+1 for c in range(4)]
    base.append(xx)
    base.extend([-x,-y] for x,y in combinations(xx,2))
    for c in (1,2,3):
        base.append([-(4*v+c+1)]+[4*w+c for w in range(v)])
for j,f in enumerate(F):
    for v,w in combinations(f,2):
        for c in range(4):
            base.append([-(R+j),-(4*v+c+1),-(4*w+c+1)])

def neg(h,n,m):
    import base64,zlib
    adj=[set(bits(ns)) for ns in n]
    for j in bits(m):
        idx=len(adj); adj.append(set(F[j]))
        for v in F[j]: adj[v].add(idx)
    cnf=[]
    for v,ns in enumerate(adj):
        if not ns: continue
        xs=[4*v+c+1 for c in range(4)]
        cnf.append(xs)
        cnf.extend([-a,-b] for a,b in combinations(xs,2))
        for p in combinations(range(4),min(3,len(ns))-1):
            cnf.append([4*w+c+1 for w in sorted(ns) for c in range(4) if c not in p])
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof=base64.b85encode(zlib.compress(('\n'.join(s.get_proof())+'\n').encode())).decode()
    print("UNRESTRICTED UNSAT: hole",list(bits(h)),"guards",list(bits(m)),
          "DRUP(zlib/base85)",proof,flush=True)
    raise SystemExit

def cover(h,n,alive):
    ff=FULL^h
    stack=[(ff,alive)]
    models=[]; seen=set()
    with Solver(name='g4',bootstrap_with=base) as s:
        for v in bits(alive):
            ns=n[v]
            for p in combinations(range(4),min(3,ns.bit_count())-1):
                s.add_clause([-(G+v)]+[4*w+c+1 for w in bits(ns) for c in range(4) if c not in p])
        while stack:
            r,t=stack.pop()
            if (r,t) in seen: continue
            seen.add((r,t))
            if any(not (br&r or bt&t) for br,bt,_ in models): continue
            if s.solve(assumptions=[R+j for j in bits(r)]+[G+v for v in bits(t)]):
                mod=set(s.get_model())
                co=tuple(next(c for c in range(4) if 4*v+c+1 in mod) for v in range(36))
                br=mask(j for j in bits(ff) if len({co[v] for v in F[j]})!=3)
                bt=mask(v for v in bits(alive) if
                        len({co[w] for w in bits(n[v])})<min(3,n[v].bit_count()))
                assert not (br&r or bt&t)
                models.append((br,bt,co))
                continue
            cf=cv=0
            for l in s.get_core():
                if l>=G: cv|=1<<(l-G)
                else: cf|=1<<(l-R)
            opts=[((INC[v]&cf).bit_count(),(INC[v]&r).bit_count(),0,v)
                  for v in bits(cv) if INC[v]&cf]
            opts.extend(((FM[j]&cv).bit_count(),(FM[j]&t).bit_count(),1,j)
                         for j in bits(cf) if FM[j]&cv)
            if not opts: neg(h,n,cf)
            _,_,kind,x=max(opts)
            if kind: stack.extend([(r&~(1<<x),t),(r,t&~FM[x])])
            else: stack.extend([(r&~INC[x],t),(r,t&~(1<<x))])
    # Independent verifier: a defeating marking must contain a bad face
    # or leave a deficient vertex untouched for each stored core coloring.
    with Solver(name='m22') as s:
        for j in bits(ff):
            for v in F[j]: s.add_clause([-(j+1),-(69+v)])
        for br,bt,_ in models:
            s.add_clause([j+1 for j in bits(br)]+[69+v for v in bits(bt)])
        assert not s.solve()
    return models

start=monotonic()
stats=defaultdict(Counter)
minimum=None
ncuts=0
example=None
stop=False
with ITotalizer(lits=list(range(1,69)),ubound=66,top_id=top) as card, \
     Solver(name='g4',bootstrap_with=geo+card.cnf.clauses) as shape:
    # Each degree-four tip costs two faces, and their incident faces
    # are disjoint, giving the unconditional lower bound 18.
    for k in range(18,67):
        if stop: break
        exhausted=False
        while monotonic()-start<225 and sum(s['holes'] for s in stats.values())<24000:
            if not shape.solve(assumptions=[-card.rhs[k]]):
                exhausted=True
                break
            mod=set(shape.get_model())
            h=mask(j for j in range(68) if j+1 in mod)
            assert h.bit_count()==k
            separated=False
            for side,sign in [(h,1),(FULL^h,-1)]:
                cc=comps(side)
                if len(cc)<=1: continue
                separated=True
                for i,comp in enumerate(cc):
                    adjc=0
                    for j in bits(comp): adjc|=DU[j]
                    u=next(bits(comp)); v=next(bits(cc[(i+1)%len(cc)]))
                    shape.add_clause([-sign*(u+1),-sign*(v+1)]+
                                     [sign*(j+1) for j in bits(adjc&~comp)])
                    ncuts+=1
            if separated: continue
            n,alive,per=hole_info(h)
            if minimum is None:
                minimum=k
                print("minimum all-nine reduction hole size",k,"faces",list(bits(h)),flush=True)
            models=cover(h,n,alive)
            row=stats[k]; row['holes']+=1; row['one_witness']+=len(models)==1
            row['sum_cover_sizes']+=len(models); row['max_cover']=max(row['max_cover'],len(models))
            row['interior_vertex_removed']+=alive.bit_count()<36
            if example is None or (k==minimum and len(models)<example[0]):
                example=(len(models),k,per,list(bits(h)),
                         [list(bits(n[d])) for d in D],
                         [''.join(map(str,co)) for _,_,co in models])
            shape.add_clause([-(j+1) if h>>j&1 else j+1 for j in range(68)])
        print("size",k,"exhaustive",exhausted,"all markings passed",dict(stats[k]),
              "seconds",round(monotonic()-start,1),flush=True)
        if not exhausted: stop=True
        if minimum is not None and k>=minimum+4: stop=True
print("minimum",minimum,"connectivity cuts",ncuts,
      "total disks",sum(s['holes'] for s in stats.values()),
      "disk-marking pairs",sum(s['holes']*(1<<(68-k)) for k,s in stats.items()))
print("example: cover size, hole size, perimeter, hole indices, actual neighborhoods in sorted D order, cover",
      example,flush=True)
```
