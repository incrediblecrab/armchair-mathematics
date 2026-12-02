```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Test whether the two local tables can be made compatible independently
# of the centered network. Replace the closed triangle-star of each
# untouched component by a virtual planar cap on its external neighbors.
# The two stars have disjoint face interiors. If each cap's entire proper
# boundary relation is in its component's extension table, the 4CT on the
# union of both caps and the centered-face edges guarantees a joint row.
# Check the actual, unrestricted join separately, even when caps exist.

rng = Random(80104)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def mask(vs): return sum(1 << v for v in vs)
def edges(F):
    return Counter(tuple(sorted(e)) for f in F for e in combinations(f,2))

def perimeter(F):
    E = edges(F)
    V = set(v for f in F for v in f)
    if not F or len(V)-len(E)+len(F)!=1 or max(E.values())>2: return None
    R = defaultdict(list)
    for (a,b),m in E.items():
        if m==1: R[a].append(b); R[b].append(a)
    if not R or any(len(z)!=2 for z in R.values()): return None
    for v in V:
        link = defaultdict(set)
        for f in F:
            if v in f:
                a,b = (x for x in f if x!=v)
                link[a].add(b); link[b].add(a)
        ds = Counter(map(len,link.values()))
        if ds[1]!=(2 if v in R else 0) or ds[1]+ds[2]!=len(link): return None
        seen = set(); todo = [next(iter(link))]
        while todo:
            x = todo.pop()
            if x not in seen: seen.add(x); todo.extend(link[x]-seen)
        if len(seen)!=len(link): return None
    start = min(R); p = [start]; last = -1
    while True:
        z = min(v for v in R[p[-1]] if v!=last)
        if z==start: break
        if z in p: return None
        last = p[-1]; p.append(z)
    return tuple(p) if len(p)==len(R) else None

@lru_cache(None)
def words(k):
    if not k: return ((),)
    return tuple(w+(c,) for w in words(k-1)
                 for c in range(min(3,max(w,default=-1)+1)+1))
@lru_cache(None)
def dissections(p):
    if len(p)==2: return ((),)
    out = []
    for t in range(1,len(p)-1):
        for mid in combinations(range(1,len(p)-1),t):
            ix = (0,)+mid+(len(p)-1,)
            root = tuple(p[i] for i in ix)
            for sub in product(*(dissections(p[a:b+1]) for a,b in zip(ix,ix[1:]))):
                out.append((root,)+sum(sub,()))
    return tuple(out)
@lru_cache(None)
def caplib(k):
    if k<=2: return (tuple(range(k)),), ((1,'edge-or-point',()),)
    ws = tuple(w for w in words(k) if all(w[i]!=w[i-1] for i in range(k)))
    allwords = (1<<len(ws))-1
    regions = {}
    out = {}
    for d in dissections(tuple(range(k))):
        code = allwords
        for q in d:
            if q not in regions:
                regions[q] = sum(1<<j for j,w in enumerate(ws)
                    if len({w[v] for v in q})<=3
                    and all(w[v]!=w[q[i-1]] for i,v in enumerate(q)))
            code &= regions[q]
        assert code
        out.setdefault(code,('dissection',d))
    # Split an interior wheel hub into two adjacent hubs, attached to
    # complementary arcs with both endpoints common. Their missing colors
    # must be different. This gives another planar sufficient cap family.
    for a,b in combinations(range(k),2):
        J = tuple(range(a,b+1))
        K = tuple(range(b,k))+tuple(range(a+1))
        if min(len(J),len(K))<3: continue
        code = 0
        for i,w in enumerate(ws):
            c = set(range(4))-{w[j] for j in J}
            d = set(range(4))-{w[j] for j in K}
            if c and d and len(c|d)>=2: code |= 1<<i
        assert code
        out.setdefault(code,('split_hub',(a,b)))
    return ws,tuple(sorted(((c,*rec) for c,rec in out.items()),
                           key=lambda x:(x[0].bit_count(),x[1],x[2])))

def lit(v,c): return 4*v+c+1
def variables(n):
    for v in range(n):
        yield [lit(v,c) for c in range(4)]
        for c,d in combinations(range(4),2): yield [-lit(v,c),-lit(v,d)]
def demand(vs):
    vs = tuple(vs)
    if vs:
        for bad in combinations(range(4),min(3,len(vs))-1):
            yield [lit(v,c) for v in vs for c in range(4) if c not in bad]

@lru_cache(maxsize=30000)
def local(k,neighbors):
    ws,cap = caplib(k)
    with Solver(name='g3',bootstrap_with=variables(k+len(neighbors))) as s:
        for ns in neighbors:
            for cl in demand(ns): s.add_clause(cl)
        tab = sum(1<<i for i,w in enumerate(ws)
                  if s.solve(assumptions=[lit(v,c) for v,c in enumerate(w)]))
    cert = next(((code.bit_count(),kind,desc) for code,kind,desc in cap if not code&~tab),None)
    return tab.bit_count(),len(ws),cert

def component_cert(F,N,s,bd):
    star = [f for f in F if any(s>>v&1 for v in f)]
    rim = perimeter(star)
    if rim is None: return 'non_disk',None
    P = tuple(v for v in rim if not s>>v&1)
    if mask(P)!=bd: return 'nonperipheral_port',None
    if len(P)>8: return 'over_width',None
    p = min(q[i:]+q[:i] for q in (P,P[::-1]) for i in range(len(P)))
    inner = tuple(bits(s))
    index = {v:i for i,v in enumerate(p+inner)}
    ns = tuple(tuple(sorted(index[w] for w in bits(N[v]))) for v in inner)
    good,total,cert = local(len(p),ns)
    return ('cap' if cert else 'no_cap'),(p,good,total,cert)

def mesh(w,h):
    F = []
    for y in range(h-1):
        for x in range(w-1):
            a = y*w+x; b,c,d = a+1,a+w+1,a+w
            F += [(a,b,c),(a,c,d)] if rng.randrange(2) else [(a,b,d),(b,c,d)]
    return F
def ann(r,k):
    while True:
        t = [0]*r
        for _ in range(k): t[rng.randrange(r)]+=1
        if max(t)<k: break
    F = []; j = 0
    for i,x in enumerate(t):
        for _ in range(x):
            F.append((i,r+j,r+(j+1)%k)); j = (j+1)%k
        F.append((i,(i+1)%r,r+j))
    if rng.randrange(2):
        F.extend((r+i,r+(i+1)%k,r+k) for i in range(k))
    else:
        p = list(range(r,r+k))
        while len(p)>3:
            j=rng.randrange(len(p)); F.append((p[j-1],p[j],p[(j+1)%len(p)])); p.pop(j)
        F.append(tuple(p))
    return F
small = [(0,1,7),(0,3,4),(0,4,5),(0,5,6),(0,6,8),(0,7,8),(1,2,7),
         (2,7,9),(2,9,10),(3,4,5),(3,5,12),(3,10,12),(5,6,8),(5,8,10),
         (5,10,12),(7,8,9),(8,9,11),(8,10,11),(9,10,11)]
least = [(0,1,9),(1,9,10),(1,2,10),(2,10,11),(2,3,11),(3,4,11),
         (4,11,12),(4,12,13),(4,5,13),(5,6,13),(6,7,13),(7,13,9),
         (7,8,9),(8,0,9),(13,9,10),(11,12,13),(10,11,13)]
disks = [('pin16',small,(mask((10,11,12)),mask((0,1,6)))),
         ('unresolved_exterior',least,(mask((5,6)),mask((12,))))]
for j in range(8):
    for w,h in ((4,3),(4,4),(5,3)): disks.append(('mesh',mesh(w,h),None))
    for r,k in ((7,4),(8,5),(9,5),(8,7)): disks.append(('ann',ann(r,k),None))

def instances(n,N,F,rim,forced):
    full = (1<<n)-1; fm = [mask(f) for f in F]
    re = [mask((v,rim[i-1])) for i,v in enumerate(rim)]
    level = {1<<v for v in range(n)}
    parts = {}
    for size in range(1,8):
        nxt = set()
        for s in level:
            bd = 0
            for v in bits(s): bd |= N[v]
            bd &= ~s
            bl = mask(i for i,f in enumerate(fm) if f&s)
            parts[s]=(bd,bl,any(s&e==e for e in re))
            if size<7: nxt.update(s|(1<<v) for v in bits(bd))
        level=nxt
    items=[]
    def add(a,b):
        p,bl,ra=parts[a];q,br,rb=parts[b];sh=(p&q).bit_count()
        if sh<2 or b&(p|a) or not(ra or rb):return
        M=((1<<len(F))-1)&~(bl|br);T=0
        for i in bits(M): T|=fm[i]
        if T==full^(a|b): items.append((a,b,p,q,M,sh))
    if forced:
        add(*forced);assert len(items)==1
    else:
        for a,(p,bl,ra) in parts.items():
            if not ra:continue
            allowed=full^(a|p);b=allowed
            while b:
                if b in parts and not(parts[b][2] and b<a):add(a,b)
                b=(b-1)&allowed
    return items

def expand(n,N,F,M):
    adj=[set(bits(ns)) for ns in N]
    for i in bits(M):
        x=len(adj);adj.append(set(F[i]))
        for v in F[i]:adj[v].add(x)
    return adj
def original(adj):
    with Solver(name='m22',bootstrap_with=variables(len(adj))) as s:
        for ns in adj:
            for cl in demand(ns):s.add_clause(cl)
        return s.solve()

t0=monotonic();stats=defaultdict(Counter); reasons=Counter();examples={}
for di,(tag,F,forced) in enumerate(disks):
    if monotonic()-t0>188:break
    R=perimeter(F);assert R
    n=1+max(map(max,F));N=[0]*n
    for v,w in edges(F):N[v]|=1<<w;N[w]|=1<<v
    items=instances(n,N,F,R,forced)
    rng.shuffle(items)
    items.sort(key=lambda t:(-t[-1], -min(t[0].bit_count(),t[1].bit_count())))
    st=stats[tag];st['disks']+=1;st['eligible']+=len(items)
    cc={}
    with Solver(name='g3',bootstrap_with=variables(n)) as s:
        def face(i):return 4*n+1+i
        def act(v):return 4*n+len(F)+1+v
        for i,f in enumerate(F):
            for v,w in combinations(f,2):
                for c in range(4):s.add_clause([-face(i),-lit(v,c),-lit(w,c)])
        for v,S in enumerate(N):
            for cl in demand(bits(S)):s.add_clause([-act(v)]+cl)
        for a,b,p,q,M,sh in items[:220]:
            for t,bd in ((a,p),(b,q)):
                if t not in cc:cc[t]=component_cert(F,N,t,bd)
            x,y=cc[a],cc[b]
            caps=int(x[0]=='cap')+int(y[0]=='cap')
            st['pair_'+str(caps)+'_caps']+=1
            if caps<2:reasons[tuple(sorted((x[0],y[0])))]+=1
            pin=[face(i) for i in bits(M)]+[act(v) for v in bits(a|b)]
            adj=expand(n,N,F,M)
            if not s.solve(assumptions=pin):
                print("EMPTY",dict(F=F,A=list(bits(a)),B=list(bits(b)),
                    M=list(bits(M)),original_SAT=original(adj)),flush=True)
                raise SystemExit
            model=set(s.get_model())
            col=[next(c for c in range(4) if lit(v,c) in model) for v in range(n)]
            for i in bits(M):
                miss=set(range(4))-{col[v] for v in F[i]}
                assert len(miss)==1
                col.append(miss.pop())
            assert all(len({col[w] for w in S})>=min(3,len(S)) for S in adj)
            st['tested']+=1
            if forced or (caps==0 and 'neither' not in examples):
                examples[tag if forced else 'neither']=dict(F=F,A=list(bits(a)),B=list(bits(b)),
                    M=list(bits(M)),A_cap=x,B_cap=y,witness=''.join(map(str,col)))
print('CASES',{g:dict(st) for g,st in stats.items()})
print('NOT_DOUBLE_CERTIFIED',dict(reasons),'LOCAL_CACHE',local.cache_info())
for tag,rec in examples.items():print('EXAMPLE',tag,rec)
```
