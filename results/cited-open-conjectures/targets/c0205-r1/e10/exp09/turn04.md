```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
import random, time

X=tuple(range(4)); Y=tuple(range(4,8)); P,Q=8,9
V=tuple(range(10))
orbits=[(0,4),(0,5),(0,6),(2,4),(2,6)]
def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a-=b
def transpose(r):
    t=[0]*len(r)
    for u,a in enumerate(r):
        for v in bits(a): t[v]|=1<<u
    return tuple(t)
def rows(E,n):
    r=[0]*n
    for u,v in E: r[u]|=1<<v
    return tuple(r)
def reach(r,u,allow):
    s=f=(1<<u)&allow
    while f:
        z=0
        for v in bits(f): z|=r[v]
        f=z&allow&~s; s|=f
    return s
def delsets(n):
    return [s for k in range(3) for s in combinations(range(n),k)]
localS=delsets(10)

# a = 1 if the extra outgoing arc of q enters X; b = 1 if the
# extra incoming arc of p leaves X. Ordinary sectors have a=b=None.
def instance(en,ex,a,b):
    ordinary=a is None
    F0={(0,4),(1,5)}
    pairs=sorted(F0|{(u,v) for T in (X,Y) for u in T for v in T if u!=v}
        |{(u,v) for u in Y for v in X}
        |{(P,u) for u in X}|{(u,P) for u in X}
        |{(Q,u) for u in Y}|{(u,Q) for u in Y}
        |({(Q,u) for u in X} if a==1 else set())
        |({(u,P) for u in Y} if b==0 else set()))
    H=[e for e in pairs if e[0] in (*Y,Q) and e[1] in (*X,P)]
    pool=IDPool()
    ed={e:pool.id(('arc',e)) for e in pairs}
    cls=[[ed[e]] for e in sorted(F0)]
    def exact(lits,n):
        if not 0<=n<=len(lits):
            cls.append([]);return
        for c in combinations(lits,n+1): cls.append([-v for v in c])
        for c in combinations(lits,len(lits)-n+1): cls.append(list(c))
    for u in V:
        od=3 if u in X else 4 if u in Y else 1+int(u==Q and not ordinary)
        ind=4 if u in X else 3 if u in Y else 1+int(u==P and not ordinary)
        exact([v for (i,j),v in ed.items() if i==u],od-int(u==ex))
        exact([v for (i,j),v in ed.items() if j==u],ind-int(u==en))
    if not ordinary:
        exact([v for (i,j),v in ed.items() if i==Q and j in X],a)
        exact([v for (i,j),v in ed.items() if i in Y and j==P],1-b)
    first={(ex,P),(ex,Q)}; last={(P,en),(Q,en)}
    full=first|last|{(P,Q),(Q,P),(ex,en)}
    virt=[full,first,last,set()]
    caps=(2,1,1,0)
    # Disallow every local cut inconsistent with strong connectivity even
    # when all exterior transfers are supplied.
    cuts=set()
    for s in localS:
        live=sum(1<<u for u in V if u not in s)
        L=(live-1)&live
        while L:
            R=live^L
            if not any((L>>u)&(R>>v)&1 for u,v in full|F0):
                cuts.add(frozenset(lit for (u,v),lit in ed.items() if (L>>u)&(R>>v)&1))
            L=(L-1)&live
    red=[]
    for c in sorted(cuts,key=lambda z:(len(z),tuple(sorted(z)))):
        if not any(d<=c for d in red): red.append(c)
    cls+=list(map(sorted,red))
    def cut(key,edge,modes):
        hit=pool.id(('hit',key))
        L=[pool.id((key,'l',u)) for u in V]
        R=[pool.id((key,'r',u)) for u in V]
        S=[pool.id((key,'s',u)) for u in V]
        for x,y,z in zip(L,R,S):
            cls.extend([[x,y,z],[-x,-y],[-x,-z],[-y,-z]])
        cls.extend([[-hit,L[edge[0]]],[-hit,R[edge[1]]]])
        for f,lit in ed.items():
            if f!=edge: cls.append([-hit,-lit,-L[f[0]],-R[f[1]]])
        ms=[]
        for i,(cap,T) in enumerate(modes):
            m=pool.id((key,'mode',i)); ms.append(m)
            for d in combinations(S,cap+1): cls.append([-m,*[-v for v in d]])
            for u,v in sorted(T): cls.append([-m,-L[u],-R[v]])
        cls.append([-hit,*ms])
        return hit
    hit=[]
    for e in H:
        z=cut(e,e,zip(caps,virt)); hit.append(z); cls.append([-z,ed[e]])
    nopassage=cut('no_local_q_to_p',(Q,P),[(0,set())])
    return pool,ed,cls,H,hit,nopassage,virt

def relaxed_wit(E,H,virt):
    wit={}
    for e in sorted(set(H)&E):
        for i,(cap,T) in enumerate(zip((2,1,1,0),virt)):
            r=rows((E-{e})|T,10)
            for s in localS:
                if len(s)>cap or e[0] in s or e[1] in s: continue
                if not (reach(r,e[0],1023^sum(1<<u for u in s))>>e[1])&1:
                    wit[e]=(i,s);break
            if e in wit: break
    return wit

def solve_case(en,ex,a,b):
    pool,ed,cls,H,hit,noqp,virt=instance(en,ex,a,b)
    def graph(model):
        pos={v for v in model if v>0}
        E={e for e,lit in ed.items() if lit in pos}
        assert len(E&set(H))==(5 if a is None else 6)
        rr=rows(E,10)
        assert reach(rr,en,255)==255 and reach(transpose(rr),ex,255)==255
        return E
    with Solver(name='g4',bootstrap_with=cls) as so:
        assert so.solve()
        # If UNSAT, an intact sector of this type always supplies a q->p path.
        nogood=so.solve(assumptions=[noqp])
        if nogood:
            E=graph(so.get_model())
            assert not (reach(rows(E,10),Q,1023)>>P)&1
        limit=5 if a is None else 6
        gates={}
        for k in range(1,limit+1):
            t=pool.id(('bound',k))
            for c in CardEnc.atleast(hit,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                so.add_clause([-t,*c])
            gates[k]=t
        lo,hi=0,limit+1
        while hi-lo>1:
            k=(lo+hi)//2
            if so.solve(assumptions=[gates[k]]): lo=k
            else: hi=k
        sols=[]
        for j in range(6):
            if not so.solve(assumptions=[gates[lo]] if lo else []): break
            E=graph(so.get_model()); wit=relaxed_wit(E,H,virt)
            assert len(wit)==lo
            sols.append((en,ex,tuple(sorted(E))))
            so.add_clause([-ed[e] for e in sorted(E)])
    print("orbit",en,ex,"extra(q-to-X, X-to-p)",a,b,"relaxed maximum",lo,
          "can lack intact q->p path",nogood,"attaining rows",list(rows(sols[0][2],10)),
          "witnesses",sorted(relaxed_wit(set(sols[0][2]),H,virt).items()),flush=True)
    return lo,nogood,sols

def build(sectors,gatearc):
    E={(24+1,24)} if gatearc else set()
    for i,(en,ex,sector) in enumerate(sectors):
        f=[8*i+j for j in range(8)]+[24,25]
        E.update((f[u],f[v]) for u,v in sector)
        nxt=(i+1)%3
        E.add((f[ex],8*nxt+sectors[nxt][0]))
    return rows(E,26)
S26=delsets(26)
assert len(S26)==352
alive=[0]*26; root=[0]*26
for j,s in enumerate(S26):
    live=[u for u in range(26) if u not in s]
    for v in live: alive[v]|=1<<j
    root[live[0]]|=1<<j
def spread(r,start):
    got=start[:]; active=sum(1<<u for u,g in enumerate(got) if g)
    while active:
        z=active&-active; active-=z; u=z.bit_length()-1
        for v in bits(r[u]):
            d=got[u]&alive[v]&~got[v]
            if d: got[v]|=d; active|=1<<v
    return got
def audit(r):
    t=transpose(r)
    for v in range(26):
        isX=v==24 or (v<24 and v%8<4)
        assert (r[v].bit_count(),t[v].bit_count())==((3,4) if isX else (4,3))
    for a in (r,t):
        if spread(a,root)!=alive: return None
    H=[]; wit={}
    for u,a in enumerate(r):
        if a.bit_count()==3: continue
        for v in bits(a):
            if t[v].bit_count()==3: continue
            H.append((u,v))
            h=list(r);h[u]^=1<<v
            init=[0]*26;init[u]=alive[u]
            bad=(alive[u]&alive[v])&~spread(h,init)[v]
            if bad: wit[u,v]=S26[(bad&-bad).bit_length()-1]
    assert len(H)==19
    return len(H)-len(wit),wit,sorted(set(H)-wit.keys())

rng=random.Random(260304)
ordinary=[]; special=[]; upper={}; gaps={}
for a,b in [(None,None),(0,0),(0,1),(1,0),(1,1)]:
    upper[a,b]=[];gaps[a,b]=[]
    for en,ex in orbits:
        z,g,sols=solve_case(en,ex,a,b)
        upper[a,b].append(z);gaps[a,b].append(g)
        (ordinary if a is None else special).extend(sols)
print("max-critical tables",upper,"intact q->p gap tables",gaps,flush=True)
trials=[((s,s,s),True) for s in ordinary]
trials += [(tuple(rng.choice(ordinary) for j in range(3)),True) for i in range(100)]
trials += [((rng.choice(ordinary),rng.choice(ordinary),s),False) for s in special for j in range(4)]
hist=Counter();best={};seen=set()
for trip,g in trials:
    r=build(trip,g)
    if r in seen: continue
    seen.add(r); res=audit(r)
    if res is None: hist[g,"not strong"]+=1; continue
    rem,wit,free=res; hist[g,rem]+=1
    bridges=[(8*i+trip[i][1],8*((i+1)%3)+trip[(i+1)%3][0]) for i in range(3)]
    for u,v in bridges:
        h=list(r);h[u]^=1<<v
        assert (u,v) in wit and not (reach(h,u,(1<<24)-1)>>v)&1
    if g not in best or rem<best[g][0]: best[g]=(rem,list(r),wit,free)
print("full 26-vertex trial counts",dict(hist),"best (rem,rows,critical separators,removable)",best)
```
