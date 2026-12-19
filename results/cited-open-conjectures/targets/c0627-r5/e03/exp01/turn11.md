```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Exhaust pure splits for arbitrary placements of the five low singletons.
# Encode A as a path in the exact automaton of 64-term zero-sum anchors.
start=monotonic()
H=tuple((4+t)<<(j-2) for j in range(2,17) for t in range(4)
        if (4+t)<<(j-2)>4)
V=tuple(range(5))+H
I={v:i+1 for i,v in enumerate(V)}
Avar=I
Bvar={v:(-I[v] if v<5 else I[v]+len(V)) for v in V}
buckets=[tuple(v for v in H if v.bit_length()==j+1) for j in range(17)]
opts=[[(s,len(s),sum((v>>(j-1))&1 for v in s) if j>=1 else 0,
        sum((v>>(j-2))&1 for v in s) if j>=2 else 0)
       for k in range(len(b)+1) for s in combinations(b,k)]
      for j,b in enumerate(buckets)]
def machine(low):
    inc=[sum((v>>j)&1 for v in low) for j in range(17)]
    root=(16,(64-len(low))//3,0,0)
    @lru_cache(None)
    def count(j,k,c,d):
        if j<0: return int(k==c==d==0)
        if not 0<=k<=4*(j+1):return 0
        return sum(count(j-1,k-h,(d+p)%4,q%4) for _,h,p,q in opts[j]
                   if (c+h-inc[j])%4==0)
    def walk(st):
        j,k,c,d=st
        for s,h,p,q in opts[j]:
            nxt=j-1,k-h,(d+p)%4,q%4
            if (c+h-inc[j])%4==0 and count(*nxt):yield s,nxt
    return root,count,walk

cases=[]
for n in (1,4):
    for low in combinations(range(5),n):
        root,c,_=machine(low)
        na=c(*root)
        nb=comb(59-root[1],38-root[1])
        print("low A",low,"anchor count",na,"splits",na*nb)
        c.cache_clear()
        if na:cases.append((low,na,nb))
print("nonempty slices",len(cases),"distinct splits",sum(a*b for _,a,b in cases),flush=True)

# Generate conditional exchanges of up to five nonzero types within a
# six-coordinate window; also record zero sums that may be paired at a
# distance. Every SAT exclusion is implied by an actual indexed exchange.
KMAX=7
pool=IDPool(start_from=2*len(V)+1)
z={(a,n):pool.id() for a in range(2) for n in range(KMAX+5)}
zn={(a,n):pool.id() for a in range(2) for n in range(KMAX+5)}
base=set()
ex=[set() for _ in range(KMAX+1)]
cap=(Avar,Bvar)
for side in range(2):
    base.add((zn[side,0],))
    for n in range(KMAX+5):
        base.add((-zn[side,n],z[side,n]))
        if n<KMAX+4:base.add((-zn[side,n],-cap[side][0],z[side,n+1]))
for v in H:base.add((-Avar[v],-Bvar[v]))
U=tuple(v for v in V if 0<v<64)
def add(a,b):
    return a^b^(((a&b)&63)<<6)
def val(t,ms):
    s=0
    for v,m in zip(t,ms):
        for _ in range(m):s=add(s,v)
    return s
for d in range(2,6):
    for t in combinations(U,d):
        union=twice=0
        for v in t:twice|=union&v;union|=v
        if union!=twice or not union&1:continue
        k=d//2
        left=defaultdict(list)
        for u in product((1,2,3),repeat=k):
            left[val(t[:k],tuple(4-m for m in u))].append(u)
        for w in product((1,2,3),repeat=d-k):
            for u in left.get(val(t[k:],w),()):
                ms=u+w
                for shift in range(18-union.bit_length()):
                    ts=tuple(v<<shift for v in t)
                    if sum(ms)<=KMAX+4 and all(v>=5 or m==1 for v,m in zip(ts,ms)):
                        for side in range(2):
                            base.add(tuple(sorted([-cap[side][v] for v in ts]
                                                  +[zn[side,sum(ms)]])))
                    for neg in range(1,(1<<d)-1):
                        delta=4-sum(ms)+4*neg.bit_count()
                        if abs(delta)>1:continue
                        req=tuple(4-m if neg>>i&1 else m for i,m in enumerate(ms))
                        x=sum(m for i,m in enumerate(req) if neg>>i&1)+(delta<0)
                        if x>KMAX or any(v<5 and m>1 for v,m in zip(ts,req)):continue
                        c=[-cap[0 if neg>>i&1 else 1][v] for i,v in enumerate(ts)]
                        if delta:c.append(-cap[int(delta>0)][0])
                        ex[x].add(tuple(sorted(c)))
print("base clauses",len(base),"exchange clauses by minimum required cutoff",
      list(map(len,ex)),flush=True)
rng=Random(170011)
def perms(sign):
    return [[sum(((((s>>(2*i))&3)+sign*((t>>(2-i))&1))%4)<<(2*i)
                 for i in range(3)) for s in range(64)] for t in range(8)]
minus,plus=perms(-1),perms(1)
def check(ah,bh,lo):
    a=Counter({v:3 for v in ah})+Counter(lo)
    b=Counter({v:3 for v in bh})+Counter(v for v in range(5) if v not in lo)
    assert sum(a.values())==64 and sum(b.values())==55 and not(a.keys()&b.keys())
    assert all(sum(n*((v>>i)&1) for v,n in a.items())%4==0 for i in range(17))
    d=[1]+[0]*63;e=d[:];trace=[]
    for j in reversed(range(17)):
        rows=[]
        for inside,terms in ((True,a),(False,b)):
            for v,n in terms.items():
                if max(v.bit_length()-1,0)!=j:continue
                t=(v<<2)>>j
                p,sh=(plus[t],64) if inside else (minus[t],1)
                for _ in range(n):
                    rows.append((v,inside,p,sh,d))
                    d=[z|(d[k]<<sh) for z,k in zip(d,p)]
                    e=[z+(e[k]<<120) for z,k in zip(e,minus[t])]
        trace.append(rows)
        d=d[::4]+[0]*48;e=e[::4]+[0]*48
    ls=[x for x in range(52) if (d[0]>>(65*x+4))&1]
    n=(e[0]>>(120*68))&((1<<120)-1)
    assert bool(ls)==bool(n)
    return ls,n,trace

def paths(trace,x):
    for i in range(10):
        pos,s=65*x+4,0
        l=[];b=[]
        for rows in reversed(trace):
            s*=4
            for v,inside,p,sh,d in reversed(rows):
                skip=(d[s]>>pos)&1
                take=pos>=sh and (d[p[s]]>>(pos-sh))&1
                if take and (not skip or i==1 or (i>1 and rng.getrandbits(1))):
                    (l if inside else b).append(v)
                    pos,s=pos-sh,p[s]
                else: assert skip
        assert (s,pos,len(l),len(b))==(0,0,x,x+4)
        assert all((sum((v>>j)&1 for v in l)-sum((v>>j)&1 for v in b))%4==0
                   for j in range(17))
        yield l,b
def translates(l,b):
    union=0
    for v in l+b:union|=v
    low=(union&-union).bit_length()-1
    w=union.bit_length()-low
    for rev in (0,1):
        f={v:v>>low for v in l+b}
        if rev:f={v:int(f"{t:0{w}b}"[::-1],2) for v,t in f.items()}
        for sh in range(18-w):
            aa=Counter(f[v]<<sh for v in l);bb=Counter(f[v]<<sh for v in b)
            if any(v not in I or (v<5 and n>1) for ds in (aa,bb) for v,n in ds.items()):
                continue
            yield tuple(sorted([-Avar[v] for v in aa]+[-Bvar[v] for v in bb]))

resolved={}
hist=Counter()
largest=-1
# Previous exhaustive slice doubles as a check, but leave it for last.
cases.sort(key=lambda t:(t[0]==(1,2,3,4),t[1]))
for low,na,nb in cases:
    if monotonic()-start>235:break
    root,count,walk=machine(low)
    clause_pool=IDPool(start_from=pool.top+1)
    stid={}
    sat=Solver(name="cadical195",bootstrap_with=list(base))
    def state(st):
        if st not in stid:stid[st]=clause_pool.id()
        return stid[st]
    queue=[root]
    sat.add_clause([state(root)])
    for st in queue:
        j=st[0]
        if j<0:continue
        es=[]
        for support,nxt in walk(st):
            if nxt not in stid:queue.append(nxt)
            t=clause_pool.id();es.append(t)
            sat.add_clause([-t,state(nxt)])
            for v in buckets[j]:
                sat.add_clause([-t,Avar[v] if v in support else -Avar[v]])
        sat.add_clause([-state(st)]+es)
    count.cache_clear()
    for v in range(5):sat.add_clause([Avar[v] if v in low else -Avar[v]])
    # Extra B types can be freely deleted, so "at least" is enough for
    # UNSAT, but equality makes every returned model threshold-length.
    sat.append_formula(CardEnc.equals([Bvar[v] for v in H],bound=38-root[1],
                                      vpool=clause_pool,encoding=EncType.seqcounter).clauses)
    active=set()
    for K in range(KMAX+1):
        for c in ex[K]:sat.add_clause(list(c))
        sat.add_clause([-z[0,K],-z[1,K+4]])
        if K<5:continue
        stop=monotonic()+max(13,min(42,(242-(monotonic()-start))/
                                         max(1,len(cases)-len(resolved))))
        while monotonic()<stop and monotonic()-start<246:
            sat.conf_budget(6000)
            ans=sat.solve_limited()
            if ans is None:continue
            if not ans:
                resolved[low]=K
                print("UNSAT low A",low,"cutoff",K,"splits",na*nb,
                      "anchor automaton states",len(stid),flush=True)
                break
            m=set(sat.get_model())
            ah=tuple(v for v in H if Avar[v] in m)
            bh=tuple(v for v in H if Bvar[v] in m)
            ls,n,tr=check(ah,bh,low)
            x=ls[0] if ls else 52
            hist[x]+=1
            if x>largest:
                largest=x
                print("largest exact min x",x,"tripled A",ah,"tripled B",bh,
                      "low A",low,"other lows in B; indexed N68",n,"layers",ls,flush=True)
            if x>K:break
            old=len(active)
            for y in ls:
                if y>K:break
                for l,b in paths(tr,y):
                    for c in translates(l,b):
                        if c not in active:sat.add_clause(list(c));active.add(c)
            assert len(active)>old
        if low in resolved or largest==52 or monotonic()-start>=246:break
        if monotonic()>=stop:
            print("slice not exhausted within budget",low,"cutoff",K,flush=True)
            break
    sat.delete()
    if largest==52:break
print("exact cutoff bounds",resolved,"splits covered",
      sum(na*nb for low,na,nb in cases if low in resolved),
      "unrestricted indexed checks by minimum x",sorted(hist.items()),flush=True)
```
