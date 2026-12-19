```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
end = start + 279
V = range(1,29)
zig = (0,8,1,7,2,6,3,5,4)
zigedges = [tuple(sorted(t)) for t in zip(zig,zig[1:])]
good = {9:{w for w in range(512)
           if any(not (w>>a&1) and w>>b&1 for a,b in zigedges)}}
for d in range(10,17):
    good[d] = {w for w in range(1<<d)
               if all(((w % (1<<i)) | ((w>>(i+1))<<i)) in good[d-1]
                      for i in range(d))}
print("Split by the entire red neighbourhood of 28. A red neighbour above q must be <=21.",
      flush=True)

def build(q, tail):
    R = tuple(range(1,q)) + tuple(tail)
    e = {ab:i for i,ab in enumerate(combinations(V,2),1)}
    top = T = len(e)+1
    cl = [[T]]
    def fresh():
        nonlocal top
        top += 1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(a for a in ls if a!=-T)))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        x=fresh()
        add(-a,x); add(-b,-c,x); add(-x,a,b); add(-x,a,c)
        return x
    def cap(xs,k):
        nonlocal top
        k-=xs.count(T)
        xs=[x for x in xs if abs(x)!=T]
        if k<0: add(); return
        if k>=len(xs): return
        enc=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cl.extend(enc.clauses)
    E=e.copy()
    E[1,2]=-T; add(-e[1,2])
    for i in range(1,28):
        E[i,28]=T if i in R else -T
        add(e[i,28] if i in R else -e[i,28])
    # For each chord ac, common red neighbours of a,c cannot occur
    # both inside and outside (a,c): that is exactly a red MC4.
    inside={ab:fresh() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,inside[a,c])
        add(-ac,-bc,-inside[a,b])
        add(-ab,-ac,-inside[b,c])
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        if left:
            return gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
    for i in range(max(q+1,3),28):
        h=D(True,7,i,27)
        add(h if i in R else -h)
    for i in range(3,29): add(-D(True,9,i,28))
    seen=-T; hs=[]
    for j in range(3,29):
        y,x=E[2,j],E[1,j]
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        if h6!=-T: hs.append(h6)
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        if j<28:
            add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        seen=gate(seen,h6,-y)
    add(seen)
    cap([-h for h in hs],len(hs)-9)
    for v in (1,2,28):
        inc=[]; out=[]
        for u in V:
            if u==v: continue
            ab=(min(u,v),max(u,v)); r=E[ab]
            # Sink = an earlier common neighbour in clockwise order after v.
            sink=inside[ab] if v<u else -inside[ab]
            inc.append(gate(-T,r,sink)); out.append(gate(-T,r,-sink))
        cap(inc,8); cap(out,8)
    d=len(R)
    bits=[-inside[u,28] for u in R]
    nodes={}
    def bdd(i,ws):
        if not ws: return -T
        if len(ws)==1<<(d-i): return T
        lo=bdd(i+1,[w>>1 for w in ws if not w&1])
        hi=bdd(i+1,[w>>1 for w in ws if w&1])
        if lo==hi: return lo
        key=i,lo,hi
        if key not in nodes:
            z=nodes[key]=fresh(); b=bits[i]
            add(-z,b,lo); add(-z,-b,hi); add(z,b,-lo); add(z,-b,-hi)
        return nodes[key]
    add(bdd(0,sorted(good[d])))
    D.cache_clear()
    return cl,top,e

def verify(cl,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof+['0']:
            if line.startswith('d '): continue
            ls=list(map(int,line.split()))
            assert ls.pop()==0
            ok,_=v.propagate(assumptions=[-a for a in ls])
            if ok: return "NOT-RUP",k
            k+=1
            if not ls: return "CHECKED",k
            v.add_clause(ls)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k

def cert(e,model):
    pos=set(model); r={ab:x in pos for ab,x in e.items()}
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

found=False
for q in (15,14,13):
    cases=[s for k in range(17-q,-1,-1) for s in combinations(range(q+1,22),k)]
    counts=Counter(); covered=[]; audit_hash=sha256()
    print("q",q,"neighbourhood cases",len(cases),flush=True)
    for tail in cases:
        if monotonic()>end-6: break
        cl,top,e=build(q,tail)
        with Solver(name="g4",bootstrap_with=cl,with_proof=True) as s:
            timer=Timer(max(1,min(11,end-monotonic()-3)),s.interrupt);timer.start()
            try: ans=s.solve_limited(expect_interrupt=True)
            finally: timer.cancel();timer.join();s.clear_interrupt()
            if ans:
                cert(e,s.get_model()); found=True; break
            if ans is None:
                status,k="UNKNOWN",s.accum_stats()["conflicts"]
            else:
                pr=s.get_proof()
                status,k=verify(cl,pr,min(end,monotonic()+13))
                if status=="CHECKED":
                    covered.append(tail)
                    audit_hash.update(f"{q} {tail} {top} {len(cl)} {k}\n".encode())
                    for line in pr: audit_hash.update((line+"\n").encode())
                del pr
            counts[status]+=1
            print("q",q,"extra red neighbours",tail,status,k,flush=True)
    print("SUMMARY",q,dict(counts),"out of",len(cases),
          "checked proof aggregate",audit_hash.hexdigest(),flush=True)
    if found or monotonic()>end-6: break
```
