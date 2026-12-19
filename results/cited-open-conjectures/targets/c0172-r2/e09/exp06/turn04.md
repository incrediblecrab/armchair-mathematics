```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

def tri(*a): return tuple(sorted(a))
def mask(xs): return sum(1 << x for x in xs)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

F14 = [(0,1,2),(0,1,7),(0,2,3),(0,3,4),(0,4,5),(0,5,6),(0,6,7),
       (1,2,8),(1,7,9),(1,8,9),(2,3,11),(2,8,10),(2,10,11),(3,4,11),
       (4,5,12),(4,11,12),(5,6,12),(6,7,13),(6,10,12),(6,10,13),
       (7,9,13),(8,9,13),(8,10,13),(10,11,12)]
maps = [list(range(14)),[1,0,2]+list(range(14,25)),[0,18,1]+list(range(25,36))]
F = [(0,1,7),(0,1,25)]
for i,m in enumerate(maps):
    omit = {(0,1,2),(0,1,7) if i<2 else (0,2,3)}
    F.extend(tri(*(m[v] for v in f)) for f in F14 if f not in omit)
F.sort()
D = {m[v]:(i,v) for i,m in enumerate(maps) for v in (3,5,9)}
DM = mask(D)
ALL = (1<<36)-1
FULL = (1<<68)-1
FM = list(map(mask,F))
INC = [mask(j for j,f in enumerate(F) if v in f) for v in range(36)]
E = defaultdict(list)
for j,f in enumerate(F):
    for e in combinations(f,2): E[e].append(j)
assert len(set(F))==68 and len(E)==102 and all(len(js)==2 for js in E.values())
NB = [0]*36
adj = [[] for _ in F]
for (v,w),(j,k) in E.items():
    NB[v] |= 1<<w; NB[w] |= 1<<v
    adj[j].append((k,(v,w))); adj[k].append((j,(v,w)))

def claws():
    for root,rf in enumerate(FM):
        if rf & DM: continue
        def arms(cur,used,h):
            for nxt,e in adj[cur]:
                nm = FM[nxt]; new = nm & ~used
                if new.bit_count()!=1 or DM & mask(e): continue
                hh = h | 1<<nxt; uu = used | new
                ds = nm & DM
                if not ds:
                    yield from arms(nxt,uu,hh)
                    continue
                assert ds.bit_count()==1
                d = ds.bit_length()-1
                i,t = D[d]
                yield (i,t,-1,uu & ~rf,hh)
                for leaf,cross in adj[nxt]:
                    if d not in cross: continue
                    fresh = FM[leaf] & ~uu
                    if fresh.bit_count()!=1: continue
                    w = next(w for w in cross if w!=d)
                    yield (i,t,maps[i].index(w),(uu|fresh)&~rf,hh|1<<leaf)
        groups = [[],[],[]]
        for a in arms(root,rf,0):
            exits = [i for i,(j,_) in enumerate(adj[root]) if a[4]>>j&1]
            assert len(exits)==1
            groups[exits[0]].append(a)
        for a in groups[0]:
            for b in groups[1]:
                if a[0]==b[0] or a[3]&b[3]: continue
                for c in groups[2]:
                    if c[0] in (a[0],b[0]) or c[3]&(a[3]|b[3]): continue
                    abc = sorted((a,b,c))
                    yield (1<<root)|a[4]|b[4]|c[4], tuple(x[1] for x in abc),tuple(x[2] for x in abc)

def shallow():
    for name,e in [('ab',(0,1))]+[('89.'+str(i+1),tri(m[8],m[9])) for i,m in enumerate(maps)]:
        curr = {mask(E[e])}
        for size in range(2,6):
            nxt = set()
            for h in curr:
                yield h,name
                if size==5: continue
                used = 0
                for j in bits(h): used |= FM[j]
                for j in bits(h):
                    for k,edge in adj[j]:
                        if not DM&mask(edge) and (FM[k]&~used).bit_count()==1:
                            nxt.add(h|1<<k)
            curr = nxt

rows = {h:(ts,loss) for h,ts,loss in claws()}
by = defaultdict(list)
for h,(ts,loss) in rows.items(): by[ts,tuple(w!=-1 for w in loss)].append(h)
mins = {h for hs in by.values() for h in hs if h.bit_count()==min(x.bit_count() for x in hs)}
sh = dict(shallow())
assert (len(sh),len(rows),len(mins))==(61,1296,264)
print("Rebuilt shallow, shortest claws, all claws:",len(sh),len(mins),len(rows),flush=True)

def core(h):
    n = NB.copy(); bd = defaultdict(set); lost = []
    for (v,w),(i,j) in E.items():
        a,b = h>>i&1,h>>j&1
        if a and b:
            n[v] ^= 1<<w; n[w] ^= 1<<v
            lost.append((v,w))
        elif a!=b:
            bd[v].add(w); bd[w].add(v)
    assert len(lost)==h.bit_count()-1 and len(bd)==h.bit_count()+2
    assert all(len(s)==2 for s in bd.values())
    start = next(iter(bd)); seen = {start}; todo = [start]
    while todo:
        for w in bd[todo.pop()]:
            if w not in seen: seen.add(w); todo.append(w)
    assert seen==set(bd)
    if h in rows:
        ts,loss = rows[h]
        want = {maps[i][t]:maps[i][w] for i,(t,w) in enumerate(zip(ts,loss)) if w!=-1}
    elif sh[h]=='ab': want = {}
    else:
        m = maps[int(sh[h][-1])-1]
        want = {m[9]:m[8]}
    for d in D:
        assert NB[d].bit_count()==4
        assert n[d]==(NB[d]^(1<<want[d]) if d in want else NB[d])
    return n

def actual_unsat(h,n,marks):
    import base64,zlib
    N = [set(bits(ns)) for ns in n]
    for j in bits(marks):
        g = len(N)
        N.append(set(F[j]))
        for v in F[j]: N[v].add(g)
    cnf = []
    for v,ns in enumerate(N):
        xx = [4*v+c+1 for c in range(4)]
        cnf.append(xx)
        cnf.extend([-a,-b] for a,b in combinations(xx,2))
        if ns:
            for p in combinations(range(4),min(3,len(ns))-1):
                cnf.append([4*w+c+1 for w in sorted(ns) for c in range(4) if c not in p])
    with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof = '\n'.join(s.get_proof())+'\n'
    print("UNRESTRICTED COUNTEREXAMPLE",list(bits(h)),list(bits(marks)),len(N),len(cnf),
          "zlib/base85 DRUP",base64.b85encode(zlib.compress(proof.encode())).decode(),flush=True)
    raise SystemExit

base = []
for v in range(36):
    xx = [4*v+c+1 for c in range(4)]
    base.append(xx)
    base.extend([-a,-b] for a,b in combinations(xx,2))
    for c in (1,2,3):
        base.append([-(4*v+c+1)]+[4*w+c for w in range(v)])
R,G = 145,213
for j,f in enumerate(F):
    for v,w in combinations(f,2):
        for c in range(4):
            base.append([-(R+j),-(4*v+c+1),-(4*w+c+1)])

def prove(h,deadline):
    n = core(h)
    ff = FULL^h
    counts = Counter()
    models = []
    stack = [(ff,ALL)]
    seen = set()
    with Solver(name='g4',bootstrap_with=base) as s:
        for v,ns in enumerate(n):
            t = min(3,ns.bit_count())
            for p in combinations(range(4),t-1):
                s.add_clause([-(G+v)]+[4*w+c+1 for w in bits(ns) for c in range(4) if c not in p])
        while stack:
            if monotonic()>deadline or counts['nodes']>=10000:
                return False,counts,models
            r,t = stack.pop()
            if (r,t) in seen: continue
            seen.add((r,t)); counts['nodes']+=1
            if any(not (br&r or bt&t) for br,bt,_ in models): continue
            a = [R+j for j in bits(r)]+[G+v for v in bits(t)]
            if s.solve(assumptions=a):
                mod = set(s.get_model())
                co = tuple(next(c for c in range(4) if 4*v+c+1 in mod) for v in range(36))
                br = mask(j for j in bits(ff) if len({co[v] for v in F[j]})!=3)
                bt = mask(v for v,ns in enumerate(n)
                          if len({co[w] for w in bits(ns)})<min(3,ns.bit_count()))
                assert not (br&r or bt&t)
                models.append((br,bt,co))
                counts['witnesses']+=1
                continue
            cf=cv=0
            for l in s.get_core():
                if l>=G: cv |= 1<<(l-G)
                else: cf |= 1<<(l-R)
            opts = [((INC[v]&cf).bit_count(),(INC[v]&r).bit_count(),0,v)
                    for v in bits(cv) if INC[v]&cf]
            opts.extend(((FM[j]&cv).bit_count(),(FM[j]&t).bit_count(),1,j)
                        for j in bits(cf) if FM[j]&cv)
            if not opts: actual_unsat(h,n,cf)
            _,_,kind,x = max(opts)
            if kind:
                stack.extend([(r&~(1<<x),t),(r,t&~FM[x])])
            else:
                stack.extend([(r&~INC[x],t),(r,t&~(1<<x))])
    # Independent coverage check: is there any marking defeating every stored
    # coloring? f_j means marked; u_v can be true only if actually untouched.
    with Solver(name='m22') as s:
        for j in bits(ff):
            for v in F[j]: s.add_clause([-(j+1),-(69+v)])
        for br,bt,_ in models:
            s.add_clause([j+1 for j in bits(br)]+[69+v for v in bits(bt)])
        assert not s.solve()
    return True,counts,models

def order(h):
    return (h not in mins,-sum(w!=-1 for w in rows[h][1]),h.bit_count(),h)
todo = sorted(sh,key=lambda h:(h.bit_count(),h))+sorted(rows,key=order)
stats = defaultdict(Counter)
paircount = Counter()
sample = None
hardest = (0,)
t0 = monotonic()
for idx,h in enumerate(todo):
    now = monotonic()
    if now-t0>242: break
    if h in sh:
        key = ('shallow',0 if sh[h]=='ab' else 1)
    else:
        key = ('shortest' if h in mins else 'longer',sum(w!=-1 for w in rows[h][1]))
    done,cc,models = prove(h,min(t0+247,now+15))
    s = stats[key]; s['attempted']+=1; s['proved']+=done; s.update(cc)
    if done:
        s['single']+=len(models)==1
        paircount[key] += 1<<(68-h.bit_count())
        if cc['nodes']>hardest[0]: hardest=(cc['nodes'],h,key,len(models))
        if key==('shortest',3) and (sample is None or len(models)<sample[0]):
            sample=(len(models),h,[''.join(map(str,co)) for _,_,co in models])
    if idx+1 in (61,97,205,300,325,600,1000):
        print("progress",idx+1,"seconds",round(monotonic()-t0,1),
              "proved",sum(s['proved'] for s in stats.values()),flush=True)
for k,s in sorted(stats.items()): print(k,dict(s),"disk-marking pairs proved",paircount[k])
print("total proved",sum(s['proved'] for s in stats.values()),"pairs",sum(paircount.values()),
      "hardest",hardest,"elapsed",round(monotonic()-t0,1))
if sample:
    size,h,cols = sample
    print("fully reduced shortest-claw sample: hole", [F[j] for j in bits(h)],
          "tips and losses",rows[h],"cover size",size,"colorings",cols[:25],
          "printed in full",size<=25)
```
