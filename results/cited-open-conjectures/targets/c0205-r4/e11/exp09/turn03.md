```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def bits(xs): return sum(1 << x for x in xs)
def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

E = [(0,1),(2,3),(0,2),(1,3),(0,4),(1,4),(2,4),(3,4),
     (5,0),(5,1),(6,2),(6,3)]
A = sorted(E+[(v,u) for u,v in E])
rows = [[(j,v) for j,(u,v) in enumerate(A) if u==i] for i in range(7)]
flip = [1,0,3,2,4,5,6]  # exchange c,d in this bag only
aflip = [A.index((flip[u],flip[v])) for u,v in A]
def gen(i,mi,mo,m):
    if i==7:
        z = list(indices(mi & mo & 31))
        if (mi|mo)&31==31 and len(z)==2:
            for t,h in (z,z[::-1]):
                if (t,h,m) <= (flip[t],flip[h],bits(aflip[j] for j in indices(m))):
                    yield t,h,m,mi,mo
        return
    yield from gen(i+1,mi,mo,m)
    for j,v in rows[i]:
        if mi>>v&1 or (i>=5 and mi>>i&1) or (v>=5 and mo>>v&1): continue
        yield from gen(i+1,mi|1<<v,mo|1<<i,m|1<<j)

def closure(r,live):
    r = [(a & live) if live>>i&1 else 0 for i,a in enumerate(r)]
    for k in indices(live):
        for i in range(len(r)):
            if r[i]>>k&1: r[i] |= r[k]
    return r
def signature(r,T):
    return bits(4*i+j for i,u in enumerate(T) for j,v in enumerate(T)
                if i!=j and r[u]>>v&1)
def minimal(xs):
    ans = []
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in ans): ans.append(x)
    return tuple(ans)

T = [(2*i,2*i+1,8+(i-1)%4,8+i) for i in range(4)]
COMP = bits(4*i+j for i in range(4) for j in range(4) if i!=j)
@lru_cache(None)
def ext(pos,sig,dead,gate=-1):
    r = [0]*12
    live = 4095 ^ bits(T[0][j] for j in indices(dead))
    if gate>=0: live &= ~(1<<(8+gate))
    for i in range(4):
        r[2*i] |= 1<<(2*((i+2)%4)+1)
    for i in range(1,4):
        for z in indices(sig if i==pos else COMP):
            r[T[i][z//4]] |= 1<<T[i][z%4]
    return signature(closure(r,live),T[0])

dead1 = (0,1,2,4,8)
classes = [dict() for _ in range(3)]
P = []
for t,h,m,mi,mo in gen(0,0,0,0):
    r = [bits(v for j,v in row if not m>>j&1) for row in rows]
    assert all((a | 1<<i)==31 for i,a in enumerate(closure(r,31)[:5]))
    term = (t,h,5,6)
    q = r+[bits([5,6,h])]
    for v in [5,6,t]: q[v] |= 128
    def passes(s):
        live = 255^bits(s)
        c = closure(q,live)
        return all((c[i]|1<<i)==live for i in indices(live))
    if not all(passes(s) for s in combinations(range(7),2)): continue
    ids = []
    for pos in (1,2,3):
        profile = []
        for dead in dead1:
            lost = (64 if pos==3 and dead&4 else 0) | (32 if pos==1 and dead&8 else 0)
            rel = [signature(closure(r,127 ^ lost ^ (1<<v)),term) for v in range(5)]
            profile.append(minimal(ext(pos,x,dead) for x in rel))
        key = tuple(profile)
        C = classes[pos-1]
        ids.append(C.setdefault(key,len(C)))
    def opts(g): return [1] if mi>>g&1 else [0] if mo>>g&1 else [0,1]
    sel = (1<<24)-1-m
    for ql,qr in product(opts(5),opts(6)):
        Q = ((mi&31)&~(1<<h)) | ql<<5 | qr<<6
        heavy = bits(j for j,(u,v) in enumerate(A) if sel>>j&1 and Q>>u&1 and not Q>>v&1)
        # With both deletions outside, every heavy arc has a bypass inside.
        for j in indices(heavy):
            u,v = A[j]
            a = r.copy()
            a[u] ^= 1<<v
            assert closure(a,127)[u]>>v&1
        L,R = (ql,(mi|mo)>>5&1),(qr,(mi|mo)>>6&1)
        P.append((t,h,m,L,R,heavy,tuple(ids)))
print("typed patterns modulo local c,d swaps:",len(P),
      "exterior profile counts by position:",[len(c) for c in classes],flush=True)

@lru_cache(None)
def cuts(t,h,m):
    base = 0
    one = {}
    term = (t,h,5,6)
    for d in (1,2):
        for S in combinations(range(7),d):
            live = 127 ^ bits(S)
            dead = bits(i for i,v in enumerate(term) if v in S)
            rel = ([ext(0,0,dead)] if d==2 else [ext(0,0,dead,g) for g in (1,2)])
            x = (live-1)&live
            while x:
                y = live^x
                crossing = bits(j for j,(u,v) in enumerate(A) if x>>u&1 and y>>v&1) & ~m
                if crossing and not crossing&(crossing-1):
                    f = bits(4*i+j for i,u in enumerate(term) if x>>u&1
                             for j,v in enumerate(term) if y>>v&1)
                    if any(not a&f for a in rel):
                        base |= crossing
                    elif d==1:
                        k = (dead1.index(dead),f)
                        one[k] = one.get(k,0) | crossing
                x = (x-1)&live
    return base,one

data = []
for t,h,m,L,R,heavy,ids in P:
    base,one = cuts(t,h,m)
    unsure = heavy & ~base
    support = {j:[] for j in indices(unsure)}
    for p,C in enumerate(classes):
        for profile,num in C.items():
            w = 0
            for (d,f),a in one.items():
                if any(not x&f for x in profile[d]): w |= a
            for j in indices(w & unsure): support[j].append((p+1,num))
    forced = sum(not ls for ls in support.values())
    data.append((forced,{j:ls for j,ls in support.items() if ls}))
print("unconditional dispensability histogram:",sorted(Counter(n for n,s in data).items()),
      flush=True)

pool = IDPool()
cnf = []
def v(*key): return pool.id(key)
def card(lits,bound,exact=False):
    f = CardEnc.equals if exact else CardEnc.atmost
    return f(lits=lits,bound=bound,vpool=pool,encoding=EncType.seqcounter).clauses

lb = min(n for n,s in data)
excess = []
for i in range(4):
    cnf.extend(card([v("p",i,a) for a in range(len(P))],1,True))
    for p,C in enumerate(classes,1):
        cnf.extend(card([v("class",i,p,k) for k in C.values()],1))
    optional = set()
    for a,(t,h,m,L,R,heavy,ids) in enumerate(P):
        z = v("p",i,a)
        for g,(q,f) in ((i,R),((i-1)%4,(L[0],1-L[1]))):
            for b,value in enumerate((q,f)):
                w = v("gate",g,b)
                cnf.append([-z,w if value else -w])
        for p,k in enumerate(ids,1):
            cnf.append([-z,v("class",i,p,k)])
        n,support = data[a]
        for j in range(n-lb):
            w = v("forced",i,j)
            cnf.append([-z,w])
            optional.add(w)
        for j,ls in support.items():
            w = v("extra",i,j)
            optional.add(w)
            cnf.append([-z,w]+[v("class",(i+p)%4,p,k) for p,k in ls])
    excess.extend(sorted(optional))

def verify(rec):
    adj = [0]*24
    ports = []
    for i,a in enumerate(rec):
        t,h,m,*_ = P[a]
        lab = [6*i+j for j in range(5)]+[6*((i-1)%4)+5,6*i+5]
        for j,(u,w) in enumerate(A):
            if not m>>j&1: adj[lab[u]] |= 1<<lab[w]
        ports.append((lab[t],lab[h]))
    repairs = [(u,ports[(i+2)%4][1]) for i,(u,h) in enumerate(ports)]
    for u,w in repairs: adj[u] |= 1<<w
    full = (1<<24)-1
    lives = [full^bits(s) for d in range(3) for s in combinations(range(24),d)]
    if not all(all((a | 1<<i)==live for i,a in enumerate(closure(adj,live)) if live>>i&1) for live in lives):
        return None
    degrees = Counter((a.bit_count(),sum(b>>u&1 for b in adj)) for u,a in enumerate(adj))
    assert degrees == {(4,3):12,(3,4):12}
    def reaches(u,w,live):
        seen = todo = 1<<u
        while todo:
            b = todo & -todo
            new = adj[b.bit_length()-1] & live & ~seen
            if new>>w&1: return True
            seen |= new
            todo = (todo^b)|new
        return False
    disp = []
    for u,a in enumerate(adj):
        for w in indices(a):
            adj[u] ^= 1<<w
            if all(reaches(u,w,live) for live in lives if live>>u&live>>w&1):
                disp.append((u,w))
            adj[u] ^= 1<<w
    for i,(u,w) in enumerate(repairs):
        shore = 31<<(6*i)
        sep = bits((6*((i-1)%4)+5,6*i+5))
        assert [(a,b) for a in indices(shore) for b in indices(adj[a]&~(shore|sep))]==[(u,w)]
    return adj,repairs,disp

# The previous explicitly checked example gives an upper bound of 16.
print("SAT variables/clauses before budget:",pool.top,len(cnf),"per-bag base",lb,flush=True)
for target in range(4*lb,17):
    with Solver(name="g4",bootstrap_with=cnf+card(excess,target-4*lb)) as sol:
        rejected = 0
        while sol.solve():
            mod = set(sol.get_model())
            rec = [next(a for a in range(len(P)) if v("p",i,a) in mod) for i in range(4)]
            result = verify(rec)
            if result is not None:
                adj,rep,disp = result
                assert len(disp)<=target
                print("first feasible bound",target,"dispensable",len(disp),
                      "strong deletions 301/301; critical",84-len(disp),flush=True)
                print("local (t,h,missing) records",[P[a][:3] for a in rec])
                print("adjacency masks",adj,"gate repairs",rep,"dispensable arcs",disp)
                break
            rejected += 1
            sol.add_clause([-v("p",i,a) for i,a in enumerate(rec)])
        else:
            print("bound",target,"UNSAT; non-strong tuples rejected",rejected,flush=True)
            continue
        break
```
