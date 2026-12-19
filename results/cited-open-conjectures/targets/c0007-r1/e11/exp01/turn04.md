```python
from itertools import combinations as choose
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Can ONE fixed pair, of gain zero on both sides, be realized in actual
# AP6-free, budget-exact 25-vertex graphs for different start patterns?
LM, RM = 0x70ff, 0x572e
def extension_counts(m,mask,left,fan):
    H={p for i,p in enumerate(choose(range(6),2)) if mask>>i&1}
    if fan: H.update((i,6) for i in range(6))
    result=[]
    for t in (0,1,2):
        shift=t if left else 0
        old=set(range(shift,shift+m))
        oldblue={(a+shift,b+shift) for a,b in H}
        new=[p for p in choose(range(m+t),2) if not set(p)<=old]
        ix={p:1<<j for j,p in enumerate(new)}
        forb=set()
        for a,b,c,d,e,f in choose(range(m+t),6):
            edges=((a,f),(b,f),(b,e),(c,e),(c,d))
            if all(p in oldblue or p in ix for p in edges):
                forb.add(sum(ix.get(p,0) for p in edges))
        assert 0 not in forb
        good=[q.bit_count() for q in range(1<<len(new))
              if all(q&z!=z for z in forb)]
        result.append((len(good),max(good),good.count(max(good))))
    return result
for m,mask,left in [(6,LM,True),(7,RM,False)]:
    z=extension_counts(m,mask,left,m==7)
    assert max(best-4*t for t,(_,best,_) in enumerate(z))==0
    print("fixed mask",hex(mask),"t=0,1,2: (legal,max added edges,#maximizers)",z,flush=True)

pool=IDPool()
def fresh(): return pool.id()
C=[]
def OR(x,y):
    if x==Z: return y
    if y==Z: return x
    v=fresh(); C.extend(([-v,x,y],[v,-x],[v,-y])); return v
def AND(x,y):
    if x==Z or y==Z:return Z
    v=fresh(); C.extend(([-v,x],[-v,y],[v,-x,-y])); return v
def bound(xs,k,lower=False,guard=()):
    enc=(CardEnc.atleast if lower else CardEnc.atmost)(lits=list(xs),bound=k,
        vpool=pool,encoding=EncType.seqcounter)
    C.extend([*guard,*c] for c in enc.clauses)
Z=fresh(); C.append([-Z])
V=range(1,26); A=range(1,19); N=range(19,25)
E={p:fresh() for p in choose(V,2)}
for i in range(1,25): C.append([E[i,25] if i>=19 else -E[i,25]])
for R,mask in ((range(1,7),LM),(N,RM)):
    for i,p in enumerate(choose(R,2)): C.append([E[p] if mask>>i&1 else -E[p]])

def scan(H,axis,reverse=False,sub=25):
    before={}; occ={}
    for i in range(1,sub+1):
        s=Z
        for p in sorted((p for p in H if p[axis]==i and p[1]<=sub),reverse=reverse):
            before[p]=s
            s=OR(s,H[p])
        occ[i]=s
    return before,occ
def survivors(H,before):
    return {p:AND(v,before[p]) for p,v in H.items()}

row1,o1=scan(E,0)
H1=survivors(E,row1)
later,o2=scan(H1,1,True)
H2=survivors(H1,later)
row3,o3=scan(H2,0)
H3=survivors(H2,row3)
col4,o4=scan(H3,1)
for p,v in H3.items(): C.append([-v,-col4[p]])

# An AP4 starting at b with greatest vertex e needs be and a later
# first-pass survivor ce, not necessarily a first-pass survivor be.
end4={p:AND(v,later[p]) for p,v in E.items()}
prior4,_=scan(end4,0)
priorcol,_=scan(E,1)
for p,v in E.items(): C.append([-v,-prior4[p],-priorcol[p]])
_,S=scan(end4,0,sub=18)
def slots(n,x,y,z,w):
    return ([x[i] for i in range(1,n)]+[y[i] for i in range(3,n+1)]+
            [z[i] for i in range(1,n-2)]+[w[i] for i in range(5,n+1)])
slack=fresh()
ss=slots(25,o1,o2,o3,o4); assert len(ss)==90
bound([-v for v in ss],1)
for v in ss: C.append([slack,v])
C.append([-slack]+[-v for v in ss])
_,a1=scan(E,0,sub=18); _,a3=scan(H2,0,sub=18)
aa=slots(18,a1,o2,a3,o4); assert len(aa)==62
bound(aa,58,True); bound(aa,61); bound(aa,60,guard=[-slack])

for q in choose(range(1,7),4): C.append([E[p] for p in choose(q,2)])
for q in choose(N,3): C.append([E[p] for p in choose(q,2)])
for u,v in choose(N,2):
    if RM>>(list(choose(N,2)).index((u,v)))&1: continue
    bound([OR(E[i,u],E[i,v]) for i in A],6,True)
for v in V: bound([e for p,e in E.items() if v in p],6,True)
for v in A: bound([e for p,e in E.items() if v in p and p[1]<=18],5,True)

# These extra constraints are guarded so failure with additional red
# constraints cannot be mistaken for failure of fixed-mask compatibility.
cross=fresh(); red4=fresh()
for q in choose(A,4): C.append([-red4]+[E[p] for p in choose(q,2)])
for u,v in choose(N,2):
    if RM>>(list(choose(N,2)).index((u,v)))&1: continue
    for a,b,c in choose(A,3):
        C.append([-cross,E[a,b],E[a,c],E[b,c],E[a,u],E[a,v],E[b,u],E[b,v],E[c,u],E[c,v]])
print("vars,clauses",pool.top,len(C),flush=True)

walls=monotonic()
patterns=list(choose(range(2,16),2))
def solve(s,ass,t):
    tm=Timer(t,s.interrupt); tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel();tm.join();s.clear_interrupt()
def check(s,miss,budget,full):
    M=set(s.get_model())
    blue={p for p,v in E.items() if v in M}
    assert len(blue)==budget and {i for i in range(1,25) if (i,25) in blue}==set(N)
    actual={a for a,b,c,d in choose(A,4) if (a,d) in blue and (b,d) in blue and (b,c) in blue}
    assert actual==set(range(1,16))-set(miss)
    for inds,mask in ((range(1,7),LM),(N,RM)):
        assert sum(1<<i for i,p in enumerate(choose(inds,2)) if p in blue)==mask
    # Direct definition, independent of both peeling networks.
    assert not any((a,f) in blue and (b,f) in blue and (b,e) in blue and
                   (c,e) in blue and (c,d) in blue for a,b,c,d,e,f in choose(V,6))
    h=sum(1<<i for i,p in enumerate(E) if p not in blue)
    redcliques=sum(not any(p in blue for p in choose(q,2)) for q in choose(V,5))
    if full: assert redcliques==0
    return h,redcliques
for budget in (90,89):
    stats=Counter();examples=[];hh=sha256();unknown=[]
    with Glucose4(bootstrap_with=C) as s:
        for m in patterns:
            ass=[slack if budget==89 else -slack]+[-S[i] if i in m else S[i] for i in range(1,16)]
            ans=solve(s,ass+[-cross,-red4],.75)
            stats[str(ans)]+=1
            if ans:
                h,n=check(s,m,budget,False)
                hh.update(bytes(m)+h.to_bytes(38,"little"))
                if not n or len(examples)<2:examples.append((m,hex(h),n))
            elif ans is None: unknown.append(m)
        print("budget",budget,"fixed-pair AP6-free completions (red relaxation)",stats,
              "digest",hh.hexdigest(),"examples (missing,red mask,red5)",examples,flush=True)

# Full a=19 instance with THIS end pair, now with no start pattern pinned.
for budget in (90,89):
    with Glucose4(bootstrap_with=C) as s:
        ass=[slack if budget==89 else -slack,red4,cross]
        r=solve(s,ass,min(30,max(1,265-(monotonic()-walls))))
        print("full avoider, fixed pair, unrestricted starts",budget,r,flush=True)
        if r:
            M=set(s.get_model());blue={p for p,v in E.items() if v in M}
            assert len(blue)==budget
            assert not any(all(p not in blue for p in choose(q,2)) for q in choose(V,5))
            assert not any(all(p in blue for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                           for a,b,c,d,e,f in choose(V,6))
            print("verified 25-vertex witness, red mask",
                  hex(sum(1<<i for i,p in enumerate(E) if p not in blue)),flush=True)
```
