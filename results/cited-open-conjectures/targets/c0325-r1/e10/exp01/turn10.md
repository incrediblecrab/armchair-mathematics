```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic
import base64, zlib
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def unpack(s):
    z=zlib.decompress(base64.b85decode(s))
    return [divmod(int.from_bytes(z[k:k+3],"little"),4096) for k in range(0,len(z),3)]

known=unpack("c-jTQy$-=p7=Yn7Id$69q7ixlr#+v3qf3yu0gFLmk~Hx%Sj>iAfeR3qV-gl+VX+x3MuX=`4RgcAa5wk>4d@3{4H8RfSz9)iI%E(rj2J~MW70NNhonoL(sFbispIUpIBt%+Bg)W>e#SPZ$~ojbbDEx(C-Ib?wP)j*3M*kR9EGb;3oqd<e1xws=rQVXDtHw93XEcvu`*F+%0k&GCJt>J{sGI4BsK")
rest=unpack("c-jTQu}Z^G6oBDhl-|oROXwinsaVO)J%fvZJVCY&f}k0)W^1=XCnpy-*9;+pLY;gDCx;XTGX)<)P!Pn;@3RLK6MDnUvaqZz8%rkSLMc>2Ei^(abiz(}6F!A+;ZNX@Vamsp{)o(xJ4#38s2xj3<7ge7<L8*CIj?h)6ZR5{gnQ4k=f%@|-aWIFB4v@XPT8bv1G~T&_zL_6PL(qyQ*z~8DV0j8m8Ej6+$guoozf_+(ka8fi6>@d%xKK;An{hlM;R`n_%d2uMgLWsGn)")
assert len(known)==65 and len(rest)==80 and len(set(known+rest))==145

@lru_cache(None)
def parts(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(min(n,h),0,-1) for q in parts(n-k,k))
@lru_cache(None)
def sec(n,h):
    if not n:return ((),)
    return tuple((k,)+q for k in range(2,h+1) if comb(k,2)<=n for q in sec(n-comb(k,2),k))
def profiles(n,m):
    ans=[]
    for p in parts(n,n):
        for o in sec(comb(n,2)-sum(comb(k,2) for k in p),len(p)):
            if len(o)<m or sum(o)>n*(m-2):continue
            L=max(p+o)
            if sum(comb(k-1,2) for k in p+o)-comb(L-1,2)>comb(n-L,2):continue
            for h in set(p):
                d=n-h;dp=[0]+[1000]*d
                for k in o:
                    for j in range(d,k-2,-1):dp[j]=min(dp[j],dp[j-k+1]+1)
                if dp[d]>m-2:break
            else:ans.append((p,o))
    return ans
P,Q=profiles(8,11),profiles(11,8)
assert len(P)==226 and len(Q)==3281

def problem(p,o,q,v):
    pool=IDPool(); clauses=[]; choices=[]; mixed=defaultdict(list)
    def card(f,vs,k):
        if f==CardEnc.atmost and len(vs)<=k:return
        if f==CardEnc.equals and len(vs)==k:
            clauses.extend([x] for x in vs);return
        if f==CardEnc.equals and len(vs)<k:clauses.append([]);return
        clauses.extend(f(lits=vs,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    pencil=[]
    for c,(pm,om,m,offset) in enumerate(((p,o,sum(q),0),(q,v,sum(p),sum(p)))):
        tag=[j for j,h in enumerate(pm) for _ in range(h)]
        for g in range(len(pm)):
            pencil.append(frozenset([19]+[offset+i for i,t in enumerate(tag) if t==g]))
        pairs={u:[] for u in combinations(range(len(tag)),2) if tag[u[0]]!=tag[u[1]]}
        owned=[[] for _ in range(m)]; cnt=Counter(om); sels=defaultdict(list); orbit={}
        for k in set(om):
            for L in combinations(range(len(tag)),k):
                if len({tag[i] for i in L})!=k:continue
                t=pool.id(); sels[k].append(t)
                if k==max(om):orbit.setdefault(tuple(sorted(pm[tag[i]] for i in L)),t)
                for u in combinations(L,2):pairs[u].append(t)
                opts=[]
                for j in range(m):
                    x=pool.id(); opts.append(x);owned[j].append(x)
                    owner=j+(sum(p) if not c else 0)
                    choices.append((x,frozenset([owner]+[offset+i for i in L])))
                    for i in L:mixed[(i,j) if c==0 else (j,i)].append(x)
                    clauses.append([-x,t])
                clauses.append([-t]+opts);card(CardEnc.atmost,opts,1)
        for k,vs in sels.items():
            if k!=2:card(CardEnc.equals,vs,cnt[k])
        for vs in pairs.values():card(CardEnc.equals,vs,1)
        clauses.extend(owned); clauses.append(list(orbit.values()))
    for vs in mixed.values():card(CardEnc.atmost,vs,1)
    return clauses,choices,pencil

def complete(pencil,chosen):
    lines=pencil+[L for x,L in chosen]
    for i in range(8):
        for j in range(8,19):
            if not any({i,j}<=L for L in lines):lines.append(frozenset((i,j)))
    F={u:L for L in lines for u in combinations(sorted(L),2)}
    assert len(F)==190==sum(comb(len(L),2) for L in lines)
    assert all(1 in (int(19 in L),sum(i<8 for i in L),sum(8<=i<19 for i in L)) for L in lines)
    return lines

def sweep(lines,inf,limit):
    p=19; cols=[]; grouped=defaultdict(list)
    for L in lines:
        if L==inf:continue
        block=sorted(L-inf)
        if p in L:cols.append(block)
        elif len(block)>=2:
            I=L&inf
            grouped[("marked",min(I)) if I else ("free",tuple(block))].append(block)
    blocks=list(grouped.values())
    g={i:j for j,col in enumerate(cols) for i in col}
    ep={pair:e for e,bs in enumerate(blocks) for block in bs for pair in combinations(block,2)}
    assert len(ep)==sum(g[i]!=g[j] for i,j in combinations(g,2))
    pool=IDPool();clauses=[]
    def lt(tag,i,j):
        assert i!=j
        return pool.id((tag,i,j)) if i<j else -pool.id((tag,j,i))
    def total(tag,items):
        for i,j,k in combinations(sorted(items),3):
            a,b,c=lt(tag,i,j),lt(tag,j,k),lt(tag,i,k)
            clauses.extend(([-a,-b,c],[a,b,-c]))
    total("event",range(len(blocks)));total("column",range(len(cols)))
    for col in cols:total("y",col)
    made={}
    def sign(e,i,j):
        if i>j:return -sign(e,j,i)
        if g[i]==g[j]:return lt("y",i,j)
        f=ep[i,j];assert f!=e
        key=(e,i,j)
        if key not in made:
            z=made[key]=pool.id()
            a,b=lt("column",g[i],g[j]),lt("event",f,e)
            clauses.extend(([a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]))
        return made[key]
    for e,bs in enumerate(blocks):
        for L in bs:
            for k in g.keys()-set(L):
                a=sign(e,L[0],k)
                for i in L[1:]:
                    b=sign(e,i,k)
                    clauses.extend(([-a,b],[a,-b]))
    with Solver(name="cadical195",bootstrap_with=clauses) as so:
        so.conf_budget(limit)
        val=so.solve_limited()
        if val is not True:return val
        pos=set(x for x in so.get_model() if x>0)
    def yes(l):return (abs(l) in pos)==(l>0)
    def order(tag,items):
        return sorted(items,key=lambda j:sum(yes(lt(tag,i,j)) for i in items if i!=j))
    gs=order("column",range(len(cols))); ys=[order("y",col) for col in cols]
    perm=[i for j in gs for i in ys[j]]
    for e in order("event",range(len(blocks))):
        for L in blocks[e]:
            q=sorted(perm.index(i) for i in L)
            assert q==list(range(q[0],q[-1]+1))
            perm[q[0]:q[-1]+1]=perm[q[0]:q[-1]+1][::-1]
    assert perm==[i for j in reversed(gs) for i in ys[j]]
    return True

start=monotonic(); results={}; counts=Counter(); surviving_orders=[]
def run(row,budget,ncovers):
    i,j=row
    C,M,pencil=problem(*P[i],*Q[j])
    old=results.setdefault(row,{"tested":[],"exhausted":False})
    inf=max(pencil,key=len)
    with Solver(name="cadical195",bootstrap_with=C) as so:
        for lits in old["tested"]:so.add_clause([-x for x in lits])
        for _ in range(ncovers):
            so.conf_budget(budget)
            result=so.solve_limited()
            if result is not True:
                if result is False:old["exhausted"]=True
                return
            pos={x for x in so.get_model() if x>0}
            chosen=[(x,L) for x,L in M if x in pos];lits=[x for x,L in chosen]
            L=complete(pencil,chosen)
            r=sweep(L,inf,25000)
            counts[str(r)]+=1
            if r is not False:
                surviving_orders.append((row,r))
                if len(surviving_orders)<=2:
                    print("sweep survivor or unknown",row,r,sorted(tuple(sorted(z)) for z in L),flush=True)
            old["tested"].append(lits);so.add_clause([-x for x in lits])

for row in known+rest:run(row,1500,1)
print("first pass coupling SAT for",sum(bool(v["tested"]) for v in results.values()),
      "profiles; exact sweep results",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
for budget,cap in ((8000,1),(30000,1),(4000,3)):
    touched=0
    for row in sorted(results,key=lambda r:len(results[r]["tested"])):
        if monotonic()-start>235:break
        v=results[row]
        if v["exhausted"] or (cap==1 and v["tested"]):continue
        run(row,budget,cap);touched+=1
    print("budget",budget,"profiles probed",touched,"abstract covers found on",
          sum(bool(v["tested"]) for v in results.values()),"profiles; fixed covers swept",dict(counts),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:break
print("whole profile owner-UNSAT:",[r for r,z in results.items() if z["exhausted"] and not z["tested"]])
print("exhausted with positive number of covers:",[r for r,z in results.items() if z["exhausted"] and z["tested"]])
print("sweep SAT or unknown cases",surviving_orders)
```
