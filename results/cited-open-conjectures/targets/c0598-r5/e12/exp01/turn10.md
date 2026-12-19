```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def add(g,m): return tuple(v|((m>>i&1)<<len(g)) for i,v in enumerate(g))+(m,)
E=list(C(range(6),2))
def slots(es): return tuple(E.index(t) for t in es)
one=defaultdict(set); two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    one[proj(e,slots(C(range(5),2)))].add(proj(e,slots((i,5) for i in range(5))))
    h=proj(e,slots(C(range(4),2)))
    u,v=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][h][u].add(v)
@lru_cache(None)
def coord(n,j):
    k=1<<j
    return (((1<<(1<<n))-1)//((1<<k)+1))<<k
@lru_cache(maxsize=8000)
def cube(n,S,h):
    z=(1<<(1<<n))-1
    for i,s in enumerate(S): z &= coord(n,s) if h>>i&1 else ~coord(n,s)
    return z
def seed(a,b,w):
    g=[0]*12
    for i,j in (list(product(range(3),range(3,6)))+[(i,i+6) for i in range(6)]+
                [(h+i,h+j) for h,k in ((0,a),(3,b)) for t,(i,j) in enumerate(C(range(3),2)) if k>>t&1]+
                [(6+i,6+j) for t,(i,j) in enumerate(E) if w>>t&1]):
        g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)
def comps(g,S):
    s=bm(S); cs=[]
    while s:
        v=s&-s
        while True:
            z=v
            for i in bits(v): z|=s&~g[i]
            if z==v: break
            v=z
        cs.append(v); s^=v
    return cs
def p6(g):
    full=(1<<len(g))-1
    def go(p,av):
        if len(p)==6: return p
        q=p[-1]; v=av&g[q]; nxt=av&~(g[q]|1<<q)
        for j in bits(v):
            h=go(p+(j,),nxt)
            if h: return h
    return next((h for i in range(len(g)) if (h:=go((i,),full^(1<<i)))),None)

# One SAT presence variable per exact mask. Unlike independent pairwise
# support tests, every obligatory opening and every marked reply must use
# the SAME coexisting present types. For any selection choose one actual
# representative per type. Learn induced-P6 clauses on their mutual edges;
# no uniform adjacency between fibers is assumed.
def test(a,b,w,extra,marks,ranks,seconds=18):
    start=monotonic()
    g=seed(a,b,w)
    for m in extra: g=add(g,m)
    assert not p6(g)
    n=len(g); low=(1<<n)-1
    best=(w.bit_count(),-w)+tuple(z for r in ranks for z in
        (int(6<=r<12), (g[r]>>6)&63))
    cls=[[j for j in range(6,n) if g[j]&63==1<<i] for i in range(6)]
    def improves(h,vs):
        e=bm(k for k,(i,j) in enumerate(E) if h[vs[i]]>>vs[j]&1)
        return ((e.bit_count(),-e)+tuple(z for r in ranks for z in
            (int(r in vs),bm(i for i,s in enumerate(vs) if h[r]>>s&1))))>best
    assert not any(improves(g,vs) for vs in product(*cls))
    kset=((1<<(1<<n))-1)&~cube(n,tuple(range(6)),0)
    for S in C(range(n),5):
        for h in one.get(pat(g,S),()): kset&=~cube(n,S,h)
    M=[]
    for m in bits(kset):
        q=m&63
        if q.bit_count()==1:
            c=cls.copy(); c[q.bit_length()-1]=[n]; h=add(g,m)
            if any(improves(h,t) for t in product(*c)): continue
        M.append(m)
    l=len(M); allm=(1<<l)-1
    cl=[v|1<<i for i,v in enumerate(g)]
    see=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
    rel=[[allm]*l for _ in range(2)]
    for S in C(range(n),4):
        t=pat(g,S)
        if all(t not in d for d in two): continue
        groups=[allm]
        for s in S: groups=[v&~see[s] for v in groups]+[v&see[s] for v in groups]
        for e in (0,1):
            for h,hs in two[e].get(t,{}).items():
                if not groups[h]: continue
                bad=0
                for k in hs: bad|=groups[k]
                if bad:
                    keep=~bad
                    for j in bits(groups[h]): rel[e][j]&=keep
    needed=bm(set(sum(cls,[]))|set(ranks))
    groups=defaultdict(list)
    for j,m in enumerate(M):
        q=m&63
        if q.bit_count()==1: groups[q.bit_length()-1,m&needed].append(j)
    pg=[(i,m,js,bm(js)) for (i,m),js in groups.items()]
    for u,(i,m,js,msk) in enumerate(pg):
        for k,t,ks,tsk in pg[:u]:
            if i==k: continue
            c=cls.copy(); c[i]=[n]; c[k]=[n+1]
            for link in (0,1):
                if not any(rel[link][j]&tsk for j in js): continue
                h=add(add(g,m),t|(link<<n))
                if any(improves(h,vs) for vs in product(*c)):
                    for j in js: rel[link][j]&=~tsk
                    for j in ks: rel[link][j]&=~msk
    comp=[x|y|1<<j for j,(x,y) in enumerate(zip(*rel))]
    adj=[s|(see[i]<<n) for i,s in enumerate(cl)]+[
        m|((s|1<<j)<<n) for j,(m,s) in enumerate(zip(M,rel[1]))]
    def contains(v):
        z=allm
        for i in bits(v): z&=see[i]
        return z
    must=set(); cond=set()
    for k in (2,3,4,5):
        for S in C(range(n),k):
            v=low; z=allm
            for i in S: v&=~cl[i]; z&=~see[i]
            cs=comps(g,S)
            if k>=3 and (k==3 or len(cs)>1) and not v: must.add(z)
            if k<=4:
                ap=contains(v)
                if k!=2:
                    h=0
                    for c in cs: h|=contains(c)
                    ap&=h
                if ap: cond.add((ap,z))
    Cs=list(CR(range(n),3)); pos={c:i for i,c in enumerate(Cs)}
    moves=[{pos[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))} for c in Cs]
    pool=allm
    while True:
        old=pool
        for z in must:
            v=z&pool
            if not v: return "obligation",len(M)
            for j in bits(pool&~v):
                if not comp[j]&v: pool &= ~(1<<j)
        for ap,z in cond:
            v=z&pool
            for j in bits(pool&ap):
                if not rel[0][j]&v: pool &= ~(1<<j)
        if old!=pool: continue
        full=low|(pool<<n)
        T=[full&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
        while all(T):
            if any(not T[pos[c]]>>r&1 for c,r in marks): return "marked",pool.bit_count()
            H={}
            for t in set(T):
                z=0
                for j in bits(t):
                    z|=adj[j]
                    if z&full==full: break
                H[t]=z
            U=[]
            for v,ds in zip(T,moves):
                for d in ds:
                    v &= H[T[d]]
                    if not v: break
                U.append(v)
            if T==U: break
            T=U
        if not all(T): return "opening",pool.bit_count()
        obs={s>>n for s in T if not s&low}
        for c,r in marks:
            for d in moves[pos[c]]:
                s=T[d]&adj[r]
                if not s: return "marked",pool.bit_count()
                if not s&low: obs.add(s>>n)
        if not obs-must: break
        must.update(obs)

    t0=monotonic(); stats=Counter(); edges={}
    with Solver(name="glucose4") as sat:
        def block(z): return [j+1 for j in bits(z)]
        obs=sorted({v&pool for v in must},key=int.bit_count)
        minimal=[]
        for v in obs:
            if not any(t&v==t for t in minimal):
                minimal.append(v); sat.add_clause(block(v))
        if l: sat.add_clause([l,-l])
        sat.set_phases([-i-1 for i in bits(pool)])
        def evar(i,j):
            key=tuple(sorted((i,j)))
            if key not in edges: edges[key]=l+len(edges)+1
            return edges[key]
        while monotonic()-t0<seconds:
            if not sat.solve(): return "UNSAT",pool.bit_count(),len(minimal),dict(stats)
            model={i for i in sat.get_model() if i>0}
            ids=[j for j in bits(pool) if j+1 in model]
            z=bm(ids); changed=False
            for j in ids:
                for k in bits(z&~comp[j]&((1<<j)-1)):
                    sat.add_clause([-j-1,-k-1]); changed=True; stats["incompatible"]+=1
            if changed: continue
            for ap,s in cond:
                for j in bits(ap&z):
                    t=s&rel[0][j]&pool
                    if not t&z:
                        sat.add_clause([-j-1]+block(t)); changed=True; stats["conditional hole"]+=1
            if changed: continue
            h=list(g)
            for j in ids:
                m=M[j]
                for k,i in enumerate(ids[:len(h)-n]):
                    can0=bool(rel[0][i]>>j&1); can1=bool(rel[1][i]>>j&1)
                    assert can0 or can1
                    if can1 and (not can0 or edges.get((i,j)) in model): m |= 1<<(n+k)
                h=list(add(h,m))
            stats["representative graphs"]+=1
            path=p6(h)
            if not path:
                return "coexistence model only",pool.bit_count(),len(ids),dict(stats)
            witness=[ids[v-n] for v in path if v>=n]
            clause=[-j-1 for j in witness]
            for u,v in C(path,2):
                if min(u,v)<n: continue
                i,j=ids[u-n],ids[v-n]
                if rel[0][i]>>j&1 and rel[1][i]>>j&1:
                    f=evar(i,j); clause.append(-f if h[u]>>v&1 else f)
            sat.add_clause(clause); stats["induced path"]+=1
        return "cutoff",pool.bit_count(),len(minimal),dict(stats)

A=(0,1,2); B=(3,4,5); D=(0,1,3)
for a,b,c,r,d,x in [(3,3,A,9,B,6),(3,7,B,6,A,9)]:
    print("forced mask 756",(a,b),test(a,b,4,[756],[(c,r),(d,x),(D,12)],(r,x)),flush=True)
# The hard full-clique seed: test coexistence even before committing to
# a shore reply. A SAT outcome is NOT an unrestricted game certificate.
for extra,marks,ranks in [
    ([],[],()),
    ([],[(A,9),(B,6)],(9,6)),
    ([4035],[(A,9),(B,12)],(9,12)),
    ([4039],[(A,9),(B,12)],(9,12)),
    ([4056],[(A,12),(B,6)],(12,6)),
    ([4056,4039+4096],[(A,12),(B,13)],(12,13))]:
    if monotonic() < 0: break
    t=monotonic()
    print("two cliques",extra,marks,test(7,7,32767,extra,marks,ranks,15),
          "seconds",round(monotonic()-t,2),flush=True)
```
