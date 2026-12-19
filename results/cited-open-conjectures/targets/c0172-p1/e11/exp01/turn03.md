```python
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict, Counter
from random import Random
from pysat.solvers import Solver
from pysat.card import CardEnc

def tri(a,b,c): return tuple(sorted((a,b,c)))
def edges(f): return combinations(f,2)

def patch(r,m,b,extra):
    steps=[0]*(m-1)+[1]*(b-1)
    r.shuffle(steps)
    i,j=0,m
    F=set()
    for s in steps:
        if s: F.add(tri(i,j,j+1)); j+=1
        else: F.add(tri(i,i+1,j)); i+=1
    O=list(range(m))+list(reversed(range(m,m+b)))
    n=m+b
    for _ in range(extra):
        if r.random()<0.45:
            a,b=r.choice([(a,b) for a,b in zip(O,O[1:]+O[:1]) if min(a,b)>=m])
            O.insert(O.index(a)+1,n); F.add(tri(a,b,n))
        else:
            f=r.choice(sorted(F)); F.remove(f)
            F.update(tri(a,b,n) for a,b in edges(f))
        n+=1
    for _ in range(r.randrange(2*n+1)):
        D=defaultdict(list)
        for f in sorted(F):
            for e in edges(f): D[e].append(f)
        cho=[]
        for (a,b),fs in D.items():
            if len(fs)!=2: continue
            c,=set(fs[0])-{a,b}; d,=set(fs[1])-{a,b}
            if max(c,d)<m or tuple(sorted((c,d))) in D: continue
            cho.append((fs,tri(a,c,d),tri(b,c,d)))
        if not cho: break
        fs,x,y=r.choice(cho)
        F.difference_update(fs); F.update((x,y))
    return n,tuple(O),tuple(sorted(F))

def neighborhood(n,F):
    N=[set() for _ in range(n)]
    for f in F:
        for a,b in edges(f): N[a].add(b); N[b].add(a)
    return N

def hall(N,m):
    W=set(range(m))
    d={u:min(3,len(N[u]))-min(3,len(N[u]&W)) for u in range(m,len(N))}
    T=[u for u in d if d[u]]
    owner={}
    def aug(u,seen):
        for v in sorted(N[u]-W-seen):
            if v in seen: continue
            seen.add(v)
            if v not in owner or aug(owner[v],seen):
                owner[v]=u; return True
        return False
    deficit=sum(d.values())-sum(aug(u,set()) for u in T for _ in range(d[u]))
    if deficit:
        for k in (2,3,4):
            for s in combinations(T,k):
                if sum(len(N[u])>=4 for u in s)<2: continue
                def excess(t): return sum(d[u] for u in t)-len(set().union(*(N[u]-W for u in t)))
                if excess(s)>0 and all(excess(t)<=0 for i in range(1,k) for t in combinations(s,i)):
                    return deficit,s
    return deficit,None

def lit(v,c): return 4*v+c+1

def exact(N,m,ws):
    cls=[]
    for v in range(len(N)):
        z=[lit(v,c) for c in range(4)]
        cls.append(z); cls.extend([-a,-b] for a,b in combinations(z,2))
    for u in range(m,len(N)):
        for banned in combinations(range(4),min(3,len(N[u]))-1):
            cls.append([lit(v,c) for v in N[u] for c in range(4) if c not in banned])
    with Solver(name='g4',bootstrap_with=cls) as s:
        return sum(1<<j for j,w in enumerate(ws) if s.solve(assumptions=[lit(i,c) for i,c in enumerate(w)]))

@lru_cache(None)
def words(m,proper=True):
    cur=[(0,)]
    for _ in range(1,m):
        cur=[w+(c,) for w in cur for c in range(min(3,max(w)+1)+1) if not proper or c!=w[-1]]
    return tuple(w for w in cur if not proper or w[-1]!=w[0])

@lru_cache(None)
def polys(a,b):
    if b<=a+1: return ((),)
    return tuple(L+R+((a,k,b),) for k in range(a+1,b) for L in polys(a,k) for R in polys(k,b))

@lru_cache(None)
def caps(m):
    ws=words(m)
    P=[]
    def add(F,hub):
        B=0
        for j,w in enumerate(ws):
            if any(all(len(set((w+(c,))[i] for i in f))==3 for f in F) for c in (range(4) if hub else (0,))):
                B|=1<<j
        assert B
        P.append((B,F))
    for F in polys(0,m-1): add(F,False)
    for k in range(3,m+1):
        for S in combinations(range(m),k):
            pairs=tuple(zip(S,S[1:]+S[:1]))
            sectors=[]
            for a,b in pairs:
                path=tuple((a+j)%m for j in range((b-a)%m+1))
                sectors.append([tuple(tri(path[i],path[j],path[h]) for i,j,h in t)
                                for t in polys(0,len(path)-1)])
            fan=tuple(tri(a,b,m) for a,b in pairs)
            for parts in product(*sectors): add(fan+sum(parts,()),True)
    return P

def canon(w):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in w)

@lru_cache(None)
def nc_match(x):
    if not x: return ((),)
    return tuple(((x[0],x[k]),)+l+r for k in range(1,len(x),2)
                 for l in nc_match(x[1:k]) for r in nc_match(x[k+1:]))

@lru_cache(None)
def kempe(m):
    ws=words(m); ids={w:j for j,w in enumerate(ws)}
    tab=[]
    for w in ws:
        row=[]
        for p in (1,2,3):
            group=[min(c,c^p) for c in w]
            switches=tuple(i for i in range(m) if group[i]!=group[(i+1)%m])
            opts=set()
            for arcs in nc_match(switches):
                regs=defaultdict(list)
                for i in range(m): regs[tuple(a<i<=b for a,b in arcs)].append(i)
                R=list(regs.values()); orbit=0
                assert all(len({group[i] for i in g})==1 for g in R)
                for flags in range(1<<len(R)):
                    v=list(w)
                    for h,g in enumerate(R):
                        if flags>>h&1:
                            for i in g: v[i]^=p
                    orbit|=1<<ids[canon(v)]
                opts.add(orbit)
            row.append(tuple(sorted(opts)))
        tab.append(row)
    for B,_ in caps(m):
        assert all(all(any(o&~B==0 for o in opts) for opts in row)
                   for j,row in enumerate(tab) if B>>j&1)
    return tab

def indices(a):
    while a:
        b=a&-a; yield b.bit_length()-1; a-=b

@lru_cache(None)
def support_cnf(m):
    n=len(words(m)); clauses=[list(range(1,n+1))]; t=n
    for j,row in enumerate(kempe(m)):
        for opts in row:
            selectors=[]
            for o in opts:
                t+=1; selectors.append(t)
                clauses.extend([-t,k+1] for k in indices(o) if k!=j)
            clauses.append([-(j+1)]+selectors)
    return clauses,t

def lower_bound(m,A,hi):
    clauses,t=support_cnf(m)
    lo=0
    while lo<hi:
        mid=(lo+hi)//2
        card=CardEnc.atmost([j+1 for j in indices(A)],bound=mid,top_id=t)
        with Solver(name='g4',bootstrap_with=clauses+card.clauses) as s:
            if s.solve(): hi=mid
            else: lo=mid+1
    return lo

r=Random(174106)
hist=Counter(); profiles=Counter(); examples=[]; details=[]
for idx in range(1500):
    m=r.choice((5,6,7))
    n,O,F=patch(r,m,r.randrange(5,11),r.randrange(1,8))
    N=neighborhood(n,F)
    if any(not (N[v]-set(range(m))) for v in range(m)): continue
    deficit,small=hall(N,m)
    if not deficit: continue
    hist['Hall failures']+=1
    if small: hist['minimal multi-high Hall set of size 2-4']+=1
    ws=words(m); A=exact(N,m,ws)
    if A.bit_count()==len(ws): continue
    fullws=words(m,False); AA=exact(N,m,fullws)
    ids={w:j for j,w in enumerate(fullws)}
    assert A==sum(1<<j for j,w in enumerate(ws) if AA>>ids[w]&1)
    vals=[((A&B).bit_count(),B.bit_count(),h) for h,(B,G) in enumerate(caps(m))]
    k=min(v[0] for v in vals)
    size,h=min((b,h) for x,b,h in vals if x==k)
    lb=lower_bound(m,A,k)
    hist['cap pairs']+=len(vals); hist['empty']+=sum(x==0 for x,b,h in vals)
    hist['singleton']+=sum(x==1 for x,b,h in vals)
    profiles[(m,lb,k)]+=1
    B,G=caps(m)[h]
    examples.append((k,k/size,not bool(small),idx,m,n,deficit,small,
                     AA.bit_count(),len(fullws),A.bit_count(),len(ws),lb,size,
                     [''.join(map(str,ws[j])) for j in indices(A&B)],O,F,G))
    details.append((idx,m,lb,k))
print("guarded cap counts (polygon, one interior vertex):",
      [(m,len(polys(0,m-1)),len(caps(m))-len(polys(0,m-1))) for m in (5,6,7)])
print("histogram",dict(hist),"nontrivial patches",len(examples))
print("(rim,minimum over abstract nonempty Kempe-closed supports,minimum over tested actual caps): count",sorted(profiles.items()))
print("patches not yet excluded for arbitrary fully guarded caps", [z for z in details if z[2]==0])
print("best actual case",min(examples))
print("best minimal multi-high case",min(e for e in examples if not e[2]))
```
