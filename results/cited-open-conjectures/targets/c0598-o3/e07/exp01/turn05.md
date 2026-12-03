```python
from itertools import combinations as comb, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import time
import networkx as nx
from pysat.solvers import Minisat22

prior={44:[0,1],46:[0,512],48:[0,1],49:[0,512],50:[0,2,266],
       51:[0,2,19,32,183,608,1023],52:[0,1,15,19,183,191,511,1023]}
cases=[(44,1),(46,512),(48,1),(49,512),(50,2),(51,32),(51,2),(51,0),
       (52,1023),(52,183),(52,19),(52,1),(52,0)]
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def edge(B,i,j):
    B[i]|=1<<j
    B[j]|=1<<i

def add(B,t):
    n=len(B)
    return [q|((t>>i&1)<<n) for i,q in enumerate(B)]+[t]

def inner(B,S):
    return sum(((B[u]>>v)&1)<<i for i,(u,v) in enumerate(comb(S,2)))

def union(xs):
    a=0
    for x in xs:
        a|=x
    return a

def connected(B,s):
    seen=s&-s
    while seen:
        new=seen|(union(B[i] for i in bits(seen))&s)
        if new==seen:
            return seen==s
        seen=new
    return False

T={h:defaultdict(set) for h in (4,5)}
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    for h in (4,5):
        S=range(h)
        key=sum(1<<j for j,(u,v) in enumerate(comb(S,2)) if abs(p[u]-p[v])==1)
        vals=tuple(sum(1<<u for u in S if abs(p[u]-p[v])==1) for v in range(h,6))
        T[h][key].add(vals+((int(abs(p[4]-p[5])==1),) if h==4 else ()))

@lru_cache(None)
def projections(n,S):
    z=((1<<n)-1)^sum(1<<v for v in S)
    a=z; base=1
    while a:
        base|=1<<a
        a=(a-1)&z
    return [base<<sum(1<<S[i] for i in bits(m)) for m in range(1<<len(S))]

def scaffold(ix,m):
    G=nx.graph_atlas(ix)
    assert not list(nx.articulation_points(G))
    B=[sum(1<<j for j in G[i]) for i in range(5)]+[0]*5
    for i in range(5):
        edge(B,i,i+5)
    pairs=list(comb(range(5),2)); pi={p:i for i,p in enumerate(pairs)}
    for j,(u,v) in enumerate(pairs):
        if m>>j&1:
            edge(B,5+u,5+v)
    aut=[a for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    def perm(m,a):
        return sum(1<<pi[tuple(sorted((a[u],a[v])))] for j,(u,v) in enumerate(pairs) if m>>j&1)
    can=[min(perm(x,a) for a in aut) for x in range(1024)]
    allowed={x for x,c in enumerate(can) if c in prior[ix] and (c.bit_count(),c)<=(m.bit_count(),m)}
    maps=[tuple([a[i] for i in range(5)]+[5+a[i] for i in range(5)]) for a in aut if perm(m,a)==m]
    return B,allowed,maps

def palette(B,allowed):
    n=len(B); groups=[[i for i in range(5,n) if B[i]&31==1<<u] for u in range(5)]
    # Forbid every incompatible private choice using at most two new vertices,
    # including replacement by the newly pinned bank vertex when it is private.
    if any(inner(B,S) not in allowed for S in product(*groups)):
        return [],[[],[]]
    valid=sum(1<<t for t in range(1,1<<n) if t&31)
    for S in comb(range(n),5):
        for (u,) in T[5][inner(B,S)]:
            valid&=~projections(n,S)[u]
    for t in list(bits(valid)):
        p=t&31
        if p.bit_count()==1:
            g=groups[:]; g[p.bit_length()-1]=[n]
            A=add(B,t)
            if any(inner(A,S) not in allowed for S in product(*g)):
                valid^=1<<t
    tr=list(bits(valid)); idx={t:i for i,t in enumerate(tr)}
    allT=(1<<len(tr))-1
    rel=[[allT for _ in tr] for _ in (0,1)]
    for S in comb(range(n),4):
        pat=T[4][inner(B,S)]
        if not pat:
            continue
        compact=[sum(1<<idx[t] for t in bits(a&valid)) for a in projections(n,S)]
        for u,v,e in pat:
            if compact[v]:
                keep=~compact[v]
                for i in bits(compact[u]):
                    rel[e][i]&=keep
    priv=[(i,(t&31).bit_length()-1) for i,t in enumerate(tr) if (t&31).bit_count()==1]
    for (i,p),(j,q) in comb(priv,2):
        if p==q:
            continue
        g=groups[:]; g[p]=[n]; g[q]=[n+1]
        A=add(add(B,tr[i]),tr[j])
        for e in (0,1):
            if e:
                edge(A,n,n+1)
            if any(inner(A,S) not in allowed for S in product(*g)):
                rel[e][i]&=~(1<<j)
                rel[e][j]&=~(1<<i)
    return tr,rel

def analyze(B,allowed,branch=False):
    tr,rel=palette(B,allowed)
    if not tr:
        return 'palette',[]
    n=len(B); nt=len(tr); full=(1<<n)-1; allT=(1<<nt)-1
    cl=[q|1<<v for v,q in enumerate(B)]
    hits=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
    groups=[(s:=sum(1<<v for v in S),union(cl[v] for v in S),
             allT&~union(hits[v] for v in S),len(S)) for k in (2,3,4) for S in comb(range(n),k)]
    glob={z for s,d,z,k in groups if d==full and (k==3 or k==4 and connected(B,s))}
    for u,v in permutations(range(n),2):
        if not B[u]&~cl[v]:
            glob.add(hits[u]&~hits[v])
    with Minisat22() as sl:
        for a in glob:
            sl.add_clause([i+1 for i in bits(a)])
        for i,t in enumerate(tr):
            both=rel[0][i]|rel[1][i]
            for j in bits(((1<<i)-1)&~both):
                sl.add_clause([-i-1,-j-1])
            demand=set()
            for u in range(n):
                if not t&~cl[u]:
                    demand.add(rel[1][i]&~hits[u])
                if not B[u]&~t:
                    demand.add(rel[0][i]&hits[u])
            for s,d,z,k in groups:
                if k==4 or d|t!=full:
                    continue
                if k==3:
                    seen=t&s
                    for _ in range(2):
                        seen|=s&union(B[u] for u in bits(seen))
                    if seen!=s:
                        continue
                demand.add(rel[0][i]&z)
            kept=[]
            for z in sorted(demand,key=int.bit_count):
                if z>>i&1 or any(x&z==x for x in kept):
                    continue
                kept.append(z)
                sl.add_clause([-i-1]+[j+1 for j in bits(z)])
        if not sl.solve():
            return 'support',[]
        live=0; unknown=allT
        while unknown:
            b=unknown&-unknown
            if sl.solve(assumptions=[b.bit_length()]):
                p=sum(1<<(x-1) for x in sl.get_model() if 0<x<=nt)
                live|=p
                unknown&=~p
            else:
                unknown^=b
        cs=list(comb(range(n),3)); idx={c:i for i,c in enumerate(cs)}
        moves=[{idx[z] for p in product(*(bits(cl[u]) for u in c))
                if (z:=tuple(sorted(p))) in idx} for c in cs]
        closed=[b|(h<<n) for b,h in zip(cl,hits)]
        closed += [t|((a|1<<i)<<n) for i,(a,t) in enumerate(zip(rel[1],tr))]
        universe=full|(live<<n)
        safe=[universe&~(closed[a]|closed[b]|closed[c]) for a,b,c in cs]
        while all(safe):
            pre={}
            for s in set(safe):
                z=0
                for v in bits(s):
                    z|=closed[v]
                    if z&universe==universe:
                        break
                pre[s]=z
            new=safe[:]
            for i,js in enumerate(moves):
                for j in js:
                    new[i]&=pre[safe[j]]
                    if not new[i]:
                        break
            if new==safe:
                break
            safe=new
        if not all(safe):
            return 'game',[]
        if not branch:
            return 'open',[]
        # Every four-cop candidate must hit all these outside-type disjunctions.
        glob.update(s>>n for s in safe if not s&full)
        lists=sorted({s&live for s in glob},key=lambda s:(s.bit_count(),s))
        for s in lists:
            sl.add_clause([i+1 for i in bits(s)])
        if not sl.solve():
            return 'opening incompatibility',[]
        best=lists[0]
        for s in lists[:12]:
            clause=[-i-1 for i in bits(s)]
            assert not sl.solve(assumptions=clause)
            reduced=list(sl.get_core())
            for x in reduced[:]:
                if len(reduced)<=1:
                    break
                alt=[y for y in reduced if y!=x]
                if not sl.solve(assumptions=alt):
                    reduced=list(sl.get_core())
            z=sum(1<<(-x-1) for x in reduced)
            if z.bit_count()<best.bit_count():
                best=z
        return 'open',[tr[i] for i in bits(best)]

start=time.monotonic()
jobs=[]
for ix,m in cases:
    B,allowed,maps=scaffold(ix,m)
    status,types=analyze(B,allowed,True)
    reps={}
    for t in types:
        canon=min(sum(1<<a[j] for j in bits(t)) for a in maps)
        reps.setdefault(canon,t)
    print(ix,m,status,'required alternatives',len(types),'symmetry branches',len(reps),
          'first masks',list(reps.values())[:10],flush=True)
    jobs.append((ix,m,B,allowed,list(reps.values())))
counts=defaultdict(Counter)
# Finish short covers first, rather than spending the budget on one large orbit set.
for ix,m,B,allowed,reps in sorted(jobs,key=lambda x:len(x[-1])):
    for t in reps:
        if time.monotonic()-start>255:
            print('partial covers',{k:dict(v) for k,v in counts.items()},flush=True)
            raise SystemExit
        status,_=analyze(add(B,t),allowed)
        counts[ix,m][status]+=1
    print('one pinned witness',ix,m,dict(counts[ix,m]),'of',len(reps),
          'elapsed',round(time.monotonic()-start,1),flush=True)
```
