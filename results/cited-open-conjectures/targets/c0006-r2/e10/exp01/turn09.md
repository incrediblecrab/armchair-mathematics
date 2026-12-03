```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from collections import defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

end = monotonic() + 278
V = range(1,28)

def build(q,tail,saturate):
    # q>=3: both 1 and 2 are red to 28. A forbidden blue path
    # either lies in [27] or starts a,28,i with i in Y.
    R=set(range(1,q))|set(tail)
    Y=set(range(q+1,28))-R
    e={ab:i for i,ab in enumerate(combinations(V,2),1)}
    top=T=len(e)+1
    cl=[[T]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def disj(xs):
        xs=list(dict.fromkeys(x for x in xs if x!=-T))
        if T in xs or any(-x in xs for x in xs): return T
        if not xs: return -T
        if len(xs)==1: return xs[0]
        z=var()
        for x in xs: add(-x,z)
        add(-z,*xs)
        return z
    def conj(x,y): return -disj((-x,-y))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c: return disj((a,b))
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

    roots=[(True,9,i,27) for i in V if i+8<=27]
    roots += [(True,7,i,27) for i in sorted(Y) if i+6<=27]
    def children(s):
        left,k,i,j=s
        if left: return (True,k,i,j-1),(False,k-1,i+1,j)
        return (False,k,i+1,j),(True,k-1,i,j-1)
    def valid(s): return s[3]-s[2]+1>=s[1]
    pool=set(roots); todo=list(roots); usable=set()
    while todo:
        s=todo.pop()
        if s[1]==1: continue
        usable.add(s[2:])
        for t in children(s):
            if valid(t) and t not in pool:
                pool.add(t); todo.append(t)
    E=e.copy()
    for ab in E:
        if ab not in usable:
            add(-e[ab]); E[ab]=-T
    # Holding the neighbourhood of 28 fixed, maximize blue on [27].
    # A formerly finite p remains finite (it may move left); an existing
    # AP7 start in the tail cannot disappear. Thus this loses no branch
    # when the p groups below are taken together.
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        a,b=children((left,k,i,j))
        return gate(D(*a),-E[i,j],D(*b))
    for s in roots: add(-D(*s))
    for i in tail: add(D(True,7,i,27))
    if saturate:
        live=defaultdict(list); critical=defaultdict(list)
        for s in roots: live[s].append(T)
        for s in sorted(pool,key=lambda t:(t[2]-t[3],t)):
            if s[1]==1: continue
            x=disj(live.pop(s,[]))
            a,b=children(s); ab=s[2:]
            if valid(a): live[a].append(x)
            if b[1]>1: live[b].append(conj(x,-E[ab]))
            critical[ab].append(conj(x,D(*b)))
        for ab,ls in critical.items(): add(-E[ab],*ls)

    ins={ab:var() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,ins[a,c]); add(-ac,-bc,-ins[a,b]); add(-ab,-ac,-ins[b,c])
        if a in R and c in R: add(-ab,-bc)
    seen=-T; hs=[]; before={}
    for j in range(3,28):
        x,y=E[1,j],E[2,j]
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        if h6!=-T: hs.append(h6)
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        before[j]=seen
        seen=gate(seen,h6,-y)
    before[28]=seen; add(seen)
    # H6 in [3,28] has size >=9 and 28 contributes at most one.
    cap([-h for h in hs],len(hs)-8)
    for v,U,k in ([(v,list(V),8) for v in (1,2)] +
                  [(v,sorted(Y),6) for v in sorted(Y) if len(Y)>=14]):
        for sign in (-1,1):
            xs=[]
            for u in U:
                if u==v: continue
                ab=min(u,v),max(u,v)
                sink=ins[ab] if v<u else -ins[ab]
                xs.append(conj(E[ab],sign*sink))
            cap(xs,k)
    D.cache_clear()
    return cl,top,e,before,len(e)-len(usable)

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

def cert(e,model,q,tail):
    pos=set(model); r={ab:x in pos for ab,x in e.items()}
    for i in V: r[i,28]=i<q or i in tail
    U=range(1,29)
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(U,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(U,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in U]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

checked={}
for q,tail,sat,groups in [
    (13,(),False,[(8,10),(11,14),(15,19),(20,27)]),
    (13,(),True,[(8,8),(9,10),(11,12),(13,14),(15,17),(18,19),(20,23),(24,27)]),
    (12,(),False,[(23,27),(18,22),(8,8),(9,11),(12,17)])]:
    if monotonic()>end-9: break
    covered=checked.setdefault((q,tail),set())
    if set(range(8,28))<=covered: continue
    base,top,e,before,unused=build(q,tail,sat)
    print("q,tail,saturation",q,tail,sat,"irrelevant prefix edges blue",unused,
          "vars,clauses",top,len(base),flush=True)
    for lo,hi in groups:
        if monotonic()>end-9: break
        if set(range(lo,hi+1))<=covered: continue
        cl=base+[[-before[lo]],[before[hi+1]]]
        with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
            timer=Timer(max(1,min(19,end-monotonic()-5)),s.interrupt);timer.start()
            try: ans=s.solve_limited(expect_interrupt=True)
            finally: timer.cancel();timer.join();s.clear_interrupt()
            print("p",lo,hi,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            if ans:
                cert(e,s.get_model(),q,tail); raise SystemExit
            if ans is False:
                pr=s.get_proof()
                result=verify(cl,pr,min(end,monotonic()+26))
                ph=sha256()
                for line in pr: ph.update((line+"\n").encode())
                print("audit",result,"proof",ph.hexdigest(),flush=True)
                if result[0]=="CHECKED-EMPTY" and not sat:
                    covered.update(range(lo,hi+1))
                if result[0]=="CHECKED-EMPTY" and sat:
                    checked.setdefault((q,tail,"maximal"),set()).update(range(lo,hi+1))
                del pr
    print("CHECKED p coverage (after irrelevant-edge deletion):",checked,flush=True)
```
