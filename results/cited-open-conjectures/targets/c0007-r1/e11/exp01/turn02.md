```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import numpy as np

def gain_tables():
    out = []
    for n in (6,7):
        E = {}
        h = np.arange(32768, dtype=np.int32)
        for i,(a,b) in enumerate(combinations(range(6),2)):
            E[a,b] = ((h>>i)&1).astype(bool)
        if n==7:
            for a in range(6):
                E[a,6] = np.ones(32768,bool)
        S,U,T,F = np.zeros((4,32768),np.int16)
        ok = np.ones(32768,bool)
        def bits(v,i): return v.astype(np.int16)<<i
        for c,d in combinations(range(n),2):
            U |= bits(E[c,d],c)
        for c,d,e in combinations(range(n),3):
            T |= bits(E[c,d]&E[c,e],e)
        for b,c,d,e in combinations(range(n),4):
            S |= bits(E[b,e]&E[c,e]&E[c,d],b)
        for b,c,d,e,f in combinations(range(n),5):
            F |= bits(E[b,f]&E[b,e]&E[c,e]&E[c,d],f)
        for a,b,c,d,e,f in combinations(range(n),6):
            ok &= ~(E[a,f]&E[b,f]&E[b,e]&E[c,e]&E[c,d])
        @lru_cache(None)
        def gain(x,y):
            if n==6:
                best=max(0,n-y.bit_count()-4)
                for q in range(1<<n):
                    if q&y: continue
                    z=q&x
                    bad=y|(q&(-2*(z&-z)) if z else 0)
                    best=max(best,q.bit_count()+n+1-bad.bit_count()-8)
            else:
                best=max(0,n-(x&~1).bit_count()-4)
                for q in range(1<<n):
                    if (q&(q-1))&x: continue
                    c=(q&y).bit_length()-1
                    s=x|(q&((1<<max(0,c))-1))
                    best=max(best,q.bit_count()+n+1-(s&~1).bit_count()-8)
            return best
        D=np.full(32768,-1,np.int8)
        x,y=(T,F) if n==6 else (S,U)
        for i in np.flatnonzero(ok):
            D[i]=gain(int(x[i]),int(y[i]))
        bounds=[]
        for d in (0,1):
            maximal=D>d
            for j in range(15):
                maximal &= (((h>>j)&1)!=0) | (D[h|(1<<j)]<=d)
            masks=list(map(int,h[maximal]))
            # Check that the monotone clauses represent the exact table.
            allowed=np.ones(32768,bool)
            for m in masks: allowed &= (h & (32767^m))!=0
            assert np.array_equal(allowed,D<=d)
            bounds.append(masks)
        out.append(bounds)
    return out

t0=monotonic()
tabs=gain_tables()
print("maximal forbidden masks, [gain<=0,gain<=1] left/right:",
      [list(map(len,t)) for t in tabs],flush=True)

pool=IDPool()
def fresh(): return pool.id()
V=range(1,26)
E={p:fresh() for p in combinations(V,2)}
C=[]
def OR(xs):
    xs=list(xs)
    v=fresh()
    C.append([-v]+xs)
    C.extend([v,-x] for x in xs)
    return v
def AND(x,y):
    v=fresh()
    C.extend(([-v,x],[-v,y],[v,-x,-y]))
    return v
def atmost(xs,k):
    C.extend(CardEnc.atmost(lits=list(xs),bound=k,vpool=pool,
                            encoding=EncType.seqcounter).clauses)
def atleast(xs,k):
    C.extend(CardEnc.atleast(lits=list(xs),bound=k,vpool=pool,
                             encoding=EncType.seqcounter).clauses)

for i in range(1,25): C.append([E[i,25] if i>=19 else -E[i,25]])
for Q in combinations(range(1,19),4):
    C.append([E[p] for p in combinations(Q,2)])
for Q in combinations(range(1,25),5):
    if Q[-1]>18: C.append([E[p] for p in combinations(Q,2)])
for v in V:
    atleast([e for p,e in E.items() if v in p],6)
for v in range(1,19):
    atleast([e for p,e in E.items() if v in p and p[1]<=18],5)
# Independent blue-edge layers. Each pass removes one edge per nonempty
# line. The four pass occupancies therefore total exactly e_B.
slack=fresh()   # true = 89; false = 90
S18={}
for scheme in (0,1):
    H=dict(E)
    slots=[]
    for step,op in enumerate((("colmin","rowmax","colmin","rowmax"),
                              ("rowmin","colmax","rowmin","colmin"))[scheme]):
        I=0 if op.startswith("row") else 1
        H2={}
        for i in V:
            line=sorted([p for p in H if p[I]==i],
                        reverse=op.endswith("max"))
            if not line: continue
            seen=H[line[0]]
            for p in line[1:]:
                if step!=3:
                    H2[p]=AND(H[p],seen)
                else:
                    C.append([-H[p],-seen])
                seen=OR([seen,H[p]])
            slots.append(seen)
        H=H2
        if scheme==1 and step==1:
            for b in range(1,16):
                S18[b]=OR(v for (i,j),v in H.items() if i==b and j<=18)
        if scheme==1 and step==2:
            for (b,f),v in H.items():
                for a in range(1,b):
                    C.append([-v,-E[a,f]])
    assert len(slots)==90
    atmost([-s for s in slots],1)
    for s in slots: C.append([slack,s])
    C.append([-slack]+[-s for s in slots])

side=fresh()
for k,(t,inds) in enumerate(zip(tabs,(range(1,7),range(19,25)))):
    es=[E[p] for p in combinations(inds,2)]
    for d,ms in enumerate(t):
        for m in ms:
            q=[x for j,x in enumerate(es) if not (m>>j)&1]
            if d==1: C.append(q)
            else:
                C.append(q+[slack])
                C.append(q+[side if k==0 else -side])

# Red-pair coverage: at most 12 vertices of [18] can be red to
# both vertices of a red tail pair (R_ord(K3,AP6)=13).
for u,v in combinations(range(19,25),2):
    hits=[OR([E[i,u],E[i,v]]) for i in range(1,19)]
    enc=CardEnc.atleast(lits=hits,bound=6,vpool=pool,encoding=EncType.seqcounter)
    C.extend([E[u,v]]+cl for cl in enc.clauses)

# With 13 internal AP4 starts, a red tail triangle sees blue edges
# to at most three of those starts. The rest would form a blue clique.
profile=fresh()
for q in combinations(range(19,25),3):
    C.append([-profile]+[E[p] for p in combinations(q,2)])
for f in range(19,25):
    for b in range(1,16):
        for a in range(1,b):
            C.append([-S18[b],-E[a,f],-E[b,f]])

print("CNF vars, clauses:",pool.top,len(C),flush=True)
def run(s,ass,sec):
    timer=Timer(sec,s.interrupt)
    timer.start()
    try:
        r=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if r is True:
        model=set(s.get_model())
        blue={p for p,e in E.items() if e in model}
        red5=sum(not any(p in blue for p in combinations(Q,2)) for Q in combinations(V,5))
        ap6=sum(all(p in blue for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(V,6))
        assert not(red5 or ap6)
        print("WITNESS",len(blue),red5,ap6,hex(sum(1<<i for i,p in enumerate(E) if p not in blue)),flush=True)
    return r
for budget in (90,89):
    with Glucose4(bootstrap_with=C) as s:
        ba=[slack if budget==89 else -slack]
        r=run(s,ba,5)
        print("unrestricted a=19",budget,r,flush=True)
        if r is not None: continue
        results=Counter()
        solved=[]
        for omitted in combinations(range(1,16),2):
            ass=ba+[profile]+[(-var if b in omitted else var) for b,var in S18.items()]
            r=run(s,ass,.85)
            results[str(r)]+=1
            if r is not None: solved.append((omitted,r))
            if r: break
        print("13-start patterns",budget,results,"decided:",solved,flush=True)
print("seconds",round(monotonic()-t0,2))
```
