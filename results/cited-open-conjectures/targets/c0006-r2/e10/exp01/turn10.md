```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

end = monotonic() + 278
V = range(1,28)

# Empty-tail branches have an exact separator characterization:
# [1,q-1] has no red MP3, and [q+1,27] has no blue AP7.
# Increasing q by one preserves the second condition. Thus if q+1
# with empty tail is excluded, we may require a red MP3 ending at q.
# Both edges from 1,2 to 28 stay red for the q considered here.

def build(q, require_obstruction):
    e={ab:i for i,ab in enumerate(combinations(V,2),1)}
    top=T=len(e)+1; cl=[[T]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def either(a,b):
        if a==T or b==T or a==-b: return T
        if a==-T or a==b: return b
        if b==-T: return a
        z=var(); add(-a,z); add(-b,z); add(-z,a,b)
        return z
    def both(a,b): return -either(-a,-b)
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T or b==c: return either(a,c)
        if c==T: return either(a,b)
        z=var()
        add(-a,z); add(-b,-c,z); add(-z,a,b); add(-z,a,c)
        return z
    def cap(xs,k):
        nonlocal top
        k-=xs.count(T)
        xs=[x for x in xs if abs(x)!=T]
        if k<0: add(); return
        if len(xs)<=k: return
        enc=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cl.extend(enc.clauses)
    roots=[(True,9,i,27) for i in range(1,20)]
    roots += [(True,7,i,27) for i in range(q+1,22)]
    def children(left,k,i,j):
        if left: return (True,k,i,j-1),(False,k-1,i+1,j)
        return (False,k,i+1,j),(True,k-1,i,j-1)
    pool=list(roots); used=set(); seen_states=set()
    while pool:
        s=pool.pop()
        if s in seen_states or s[1]==1 or s[3]-s[2]+1<s[1]: continue
        seen_states.add(s); used.add(s[2:]); pool.extend(children(*s))
    E=e.copy()
    for ab in E:
        if ab not in used: E[ab]=-T; add(-e[ab])
    assert E[1,2]==-T
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        a,b=children(left,k,i,j)
        return gate(D(*a),-E[i,j],D(*b))
    for root in roots: add(-D(*root))
    I={ab:var() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,I[a,c]); add(-ac,-bc,-I[a,b]); add(-ab,-ac,-I[b,c])
        if c<q: add(-ab,-bc)
    if require_obstruction:
        obs=[]
        for b in range(2,q):
            incoming=-T
            for a in range(1,b): incoming=either(incoming,E[a,b])
            obs.append(both(incoming,E[b,q]))
        add(*obs)
    seen=-T; hs=[]; before={}
    for j in range(3,28):
        x,y=E[1,j],E[2,j]
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        if h6!=-T: hs.append(h6)
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        before[j]=seen; seen=gate(seen,h6,-y)
    before[28]=seen; add(seen)
    cap([-h for h in hs],len(hs)-8)
    Y=list(range(q+1,28))
    for v,U,k in ([(v,list(V),8) for v in (1,2)] +
                  [(v,Y,6) for v in Y if len(Y)>=14]):
        for sign in (-1,1):
            xs=[]
            for u in U:
                if u==v: continue
                ab=min(u,v),max(u,v)
                side=I[ab] if v<u else -I[ab]
                xs.append(both(E[ab],sign*side))
            cap(xs,k)
    D.cache_clear()
    return cl,top,e,before,len(e)-len(used)

def verify(cl,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=cl) as v:
        for line in proof+['0']:
            if line.startswith('d '): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-u for u in c])
            if ok: return "NOT-RUP",k
            k+=1
            if not c: return "CHECKED-EMPTY",k
            v.add_clause(c)
            if k%1024==0 and monotonic()>deadline: return "CHECK-TIMEOUT",k

def cert(e,model,q):
    pos=set(model); r={ab:x in pos for ab,x in e.items()}
    for i in V: r[i,28]=i<q
    W=range(1,29)
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(W,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(W,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in W]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

completed={14}
for q,groups in [(13,[(15,17),(18,19),(20,23),(24,25),(26,27)]),
                 (12,[(26,27),(24,25),(20,23),(16,19),(12,15),(9,11),(8,8)])]:
    if monotonic()>end-9: break
    obstruct=q+1 in completed
    base,top,e,before,unused=build(q,obstruct)
    covered=set(range(8,15)) if q==13 else set()
    print("q",q,"empty tail; force maximal separator",obstruct,
          "irrelevant edges",unused,"initial checked p",sorted(covered),flush=True)
    for lo,hi in groups:
        if monotonic()>end-9: break
        cl=base+[[-before[lo]],[before[hi+1]]]
        with Solver(name="g4",bootstrap_with=cl,with_proof=True) as s:
            timer=Timer(max(1,min(30,end-monotonic()-5)),s.interrupt);timer.start()
            try: ans=s.solve_limited(expect_interrupt=True)
            finally: timer.cancel();timer.join();s.clear_interrupt()
            print("p",lo,hi,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            if ans:
                cert(e,s.get_model(),q); raise SystemExit
            if ans is False:
                pr=s.get_proof()
                result=verify(cl,pr,min(end,monotonic()+52))
                ch=sha256(f"p cnf {top} {len(cl)}\n".encode())
                for c in cl: ch.update((" ".join(map(str,c))+" 0\n").encode())
                ph=sha256()
                for line in pr: ph.update((line+"\n").encode())
                print("audit",result,"CNF",ch.hexdigest(),"proof",ph.hexdigest(),flush=True)
                if result[0]=="CHECKED-EMPTY": covered.update(range(lo,hi+1))
                del pr
    if covered==set(range(8,28)): completed.add(q)
    print("q",q,"checked p",sorted(covered),"completed empty-tail q",sorted(completed),flush=True)
```
