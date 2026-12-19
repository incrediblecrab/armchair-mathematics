```python
from itertools import combinations as C, combinations_with_replacement as R, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Hard seed: two K6's joined by a matching. Test a departure onto an
# as-yet unnamed vertex u. Once there, allow that cop to stay indefinitely
# while the other two move, or to return to a named vertex. A type u is
# impossible if its existence defeats a required state or empties an opening.
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s ^= v
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(C(S,2)) if g[u]>>v&1)
def slots(es): return tuple(E.index(t) for t in es)
E=list(C(range(6),2))
two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    h=proj(e,slots(C(range(4),2)))
    u,v=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][h][u].add(v)
g=[(63^(1<<i))|(1<<(6+i)) for i in range(6)]+[
    ((63^(1<<i))<<6)|(1<<i) for i in range(6)]
n=12; low=4095
# A P6 contains at most two vertices of each clique, so a single
# additional vertex cannot already create one.
M=[m for m in range(1,4096) if m&63]
l=len(M); allm=(1<<l)-1; full=(1<<(n+l))-1
seen=[bm(j for j,m in enumerate(M) if m>>i&1) for i in range(n)]
cl=[s|1<<i for i,s in enumerate(g)]
rel=[[allm]*l for _ in range(2)]
for S in C(range(n),4):
    h=pat(g,S); groups=[allm]
    for i in S: groups=[z&~seen[i] for z in groups]+[z&seen[i] for z in groups]
    for link in (0,1):
        for t,ks in two[link].get(h,{}).items():
            z=0
            for k in ks: z|=groups[k]
            for j in bits(groups[t]): rel[link][j]&=~z
compat=[x|y|1<<i for i,(x,y) in enumerate(zip(*rel))]
adj=[s|(seen[i]<<n) for i,s in enumerate(cl)]+[
    m|((y|1<<j)<<n) for j,(m,y) in enumerate(zip(M,rel[1]))]
def comps(S):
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
def contains(s):
    z=allm
    for i in bits(s): z&=seen[i]
    return z
must0=set(); cond=set()
for k in range(2,6):
    for S in C(range(n),k):
        v=low; z=allm
        for i in S: v&=~cl[i]; z&=~seen[i]
        cs=comps(S)
        if k>=3 and (k==3 or len(cs)>1) and not v: must0.add(z)
        if k<=4:
            ap=contains(v)
            if k!=2:
                h=0
                for c in cs: h|=contains(c)
                ap&=h
            if ap: cond.add((ap,z))

Cs=list(R(range(n),3)); ci={c:i for i,c in enumerate(Cs)}
Ps=list(R(range(n),2)); pi={p:i for i,p in enumerate(Ps)}
def moves(c,index):
    return sorted({index[tuple(sorted(d))] for d in product(*(bits(cl[i]) for i in c))})
cm=[moves(c,ci) for c in Cs]; pm=[moves(p,pi) for p in Ps]
split=[[(u,pi[c[:j]+c[j+1:]]) for j,u in enumerate(c)] for c in Cs]
trip=[[ci[tuple(sorted(p+(k,)))] for p in Ps] for k in range(n)]
pairbase=[full&~(adj[i]|adj[j]) for i,j in Ps]
# Exact closed-neighborhood unions on the overestimating type graph.
tabs=[]
for j in range(0,len(adj),8):
    a=[0]
    for s in adj[j:j+8]: a += [v|s for v in a]
    tabs.append(a)
@lru_cache(maxsize=12000)
def hood(t):
    if t.bit_count()<22:
        h=0
        for j in bits(t): h|=adj[j]
        return h
    h=0
    for a,b in zip(tabs,t.to_bytes((t.bit_length()+7)//8,'little')):
        if b: h|=a[b]
        if h==full: break
    return h
def inter(ds,H,t):
    for d in ds:
        t &= H[d]
        if not t: break
    return t
def game(pool):
    f=low|(pool<<n)
    T=[f&~(adj[i]|adj[j]|adj[k]) for i,j,k in Cs]
    while all(T):
        H=list(map(hood,T)); U=[inter(ds,H,t) for ds,t in zip(cm,T)]
        if U==T: return T,H
        T=U
    return T,None
A=(0,1,2); B=(3,4,5)
def run(marked,deadline):
    mt=[(ci[c],r) for c,r in marked]
    must=set(must0); pool=allm
    # These tests use no rank tie-breaks. The automorphisms preserve the
    # entire set of marked states and never exchange Q with its witnesses.
    fs=[]
    for p in permutations(range(6)):
        f=p+tuple(j+6 for j in p)
        if {(tuple(sorted(f[j] for j in c)),f[r]) for c,r in marked}==set(marked):
            fs.append(f)
    index={m:j for j,m in enumerate(M)}
    def orbit(j):
        m=M[j]
        return {index[bm(f[i] for i in bits(m))] for f in fs}
    for sweep in range(1,12):
        while True:
            old=pool
            for z in must:
                v=z&pool
                if not v: return "closed: mandatory type set empty",sweep
                for j in bits(pool&~v):
                    if not compat[j]&v: pool ^= 1<<j
            for ap,z in cond:
                v=z&pool
                for j in bits(pool&ap):
                    if not rel[0][j]&v: pool ^= 1<<j
            if old!=pool: continue
            T,H=game(pool)
            if not H: return "closed: empty named opening",sweep
            if any(not T[d]>>r&1 for d,r in mt): return "closed: marked state",sweep
            obs={t>>n for t in T if not t&low}
            for c,r in mt:
                for d in cm[c]:
                    v=T[d]&adj[r]
                    if not v: return "closed: no reply",sweep
                    if not v&low: obs.add(v>>n)
            if not obs-must: break
            must.update(obs)
        f=low|(pool<<n)
        # If the cop on u goes to k, the other two can move independently.
        ret=[[inter(ds,[H[i] for i in trip[k]],f) for ds in pm] for k in range(n)]
        retcache={}
        def check(j):
            m=M[j]
            # The actual robber must be nonadjacent to the stationary u;
            # unnamed vertices of the same type are not assumed identical.
            reg=(low&~m)|((pool&rel[0][j])<<n)
            if m not in retcache:
                retcache[m]=[inter(bits(m),[ret[k][i] for k in range(n)],f)
                             for i in range(len(Ps))]
            U=[v&reg&z for v,z in zip(pairbase,retcache[m])]
            rounds=0
            while all(U):
                hu=list(map(hood,U)); V=[inter(ds,hu,u) for ds,u in zip(pm,U)]
                if V==U: break
                U=V; rounds+=1
            if not all(U): return "anchored opening",rounds
            back=[inter(ds,hu,f) for ds in pm]
            for d,r in mt:
                if any(m>>k&1 and not back[i]>>r&1 for k,i in split[d]):
                    return "departure from marked",rounds
            for d,v in enumerate(T):
                for k,i in split[d]:
                    if m>>k&1: v &= back[i]
                if not v: return "departure from opening",rounds
            return "live",rounds
        pending=pool; bad=0; stats=Counter(); reps=0
        for j in sorted(bits(pool),key=lambda j:(rel[0][j]&pool).bit_count()):
            if not pending>>j&1: continue
            if monotonic()>deadline:
                print("partial sweep",sweep,"completed orbits",reps,"classified types",dict(stats),
                      "unexamined",pending.bit_count(),flush=True)
                return "cutoff",pool.bit_count(),bad.bit_count()
            orb=bm(orbit(j))
            assert orb&pool==orb
            pending &= ~orb
            st,depth=check(j); reps+=1; stats[st]+=orb.bit_count()
            if st!="live": bad|=orb
        print("marked",marked,"sweep",sweep,"pool",pool.bit_count(),"orbits",reps,
              "anchored checks",dict(stats),flush=True)
        if not bad: return "relaxation fixed; not an evasion certificate",pool.bit_count()
        pool &= ~bad
    return "sweep limit",pool.bit_count()
start=monotonic()
for marks,limit in [((),60),(((A,9),(B,6)),145),(((A,9),),55)]:
    print("result",marks,run(marks,min(start+277,monotonic()+limit)),
          "elapsed",round(monotonic()-start,1),flush=True)
```
