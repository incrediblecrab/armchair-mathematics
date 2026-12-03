```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

end = monotonic() + 278
V = range(1,29)
C = range(3,28)

# At the opposite degree extreme, let Y=N_blue(28)\{q}.
# No y in Y can start a blue AP7 in [27]: prepend q,28.
# R(4,7)=21 gives |Y|<=20, hence d_R(28)>=6.
# At degree 6, |Y|=20. Each x outside Y must start an AP7
# on {x} union Y: this 21-set forces a copy and no y may start it.
def build(q, saturate):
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
    def either(a,b):
        if a==T or b==T or a==-b: return T
        if a==-T or a==b: return b
        if b==-T: return a
        z=var(); add(-a,z); add(-b,z); add(-z,a,b)
        return z
    def both(a,b): return -either(-a,-b)
    def gate(a,b,c):
        if a==T or b==T or c==T or b==c: return either(a,both(b,c))
        if -T in (b,c) or b==-c: return a
        if a==-T: return both(b,c)
        z=var()
        add(-a,z); add(-b,-c,z); add(-z,a,b); add(-z,a,c)
        return z
    def cap(xs,k):
        nonlocal top
        k-=xs.count(T)
        xs=[x for x in xs if abs(x)!=T]
        if k<0: add(); return
        if k>=len(xs): return
        enc=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv); cl.extend(enc.clauses)
    E=e.copy(); E[1,2]=-T; add(-e[1,2])
    for i in range(1,28):
        if i<q: E[i,28]=T
        elif i==q or i>=22 or q==7: E[i,28]=-T
        if abs(E[i,28])==T: add(e[i,28] if E[i,28]==T else -e[i,28])
    red=[E[i,28] for i in range(1,28)]
    cap(red,6); cap([-r for r in red],21)
    Y={i:(-E[i,28] if i>q else -T) for i in range(1,28)}
    I={ab:var() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,I[a,c]); add(-ac,-bc,-I[a,b]); add(-ab,-ac,-I[b,c])
    @lru_cache(None)
    def step(left,i,j):
        return both(-E[i,j],Y[j if left else i])
    @lru_cache(None)
    def D(restricted,left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        edge=step(left,i,j) if restricted else -E[i,j]
        if left:
            return gate(D(restricted,left,k,i,j-1),edge,D(restricted,False,k-1,i+1,j))
        return gate(D(restricted,left,k,i+1,j),edge,D(restricted,True,k-1,i,j-1))
    for i in range(1,28):
        h=D(False,True,7,i,27)
        add(-Y[i],-h)
        add(Y[i],D(True,True,7,i,27))
        if i>max(q,2):
            add(-E[i,28],h); add(E[i,28],-h)
    for i in range(3,21): add(-D(False,True,9,i,28))
    seen=-T; hs=[]; before={}
    for j in range(3,29):
        x,y=E[1,j],E[2,j]
        h,k=D(False,False,6,3,j),D(False,False,8,3,j)
        if h!=-T: hs.append(h)
        add(-k,x); add(-k,y); add(-seen,x,y)
        if j<28: add(-x,k,seen); add(-y,h,seen); add(-x,-y,k)
        before[j]=seen; seen=gate(seen,h,-y)
    before[29]=seen; add(seen)
    cap([-h for h in hs],len(hs)-9)
    for v in range(1,28):
        for sign in (-1,1):
            xs=[]
            for u in range(q+1,28):
                if u==v: continue
                ab=min(u,v),max(u,v)
                side=I[ab] if v<u else -I[ab]
                xs.append(both(both(E[ab],Y[u]),sign*side))
            cap(xs,6)
    if saturate:
        # Maximize blue on [27] with the star of 28 fixed. Old finite
        # hits remain finite. The new p is determined only afterwards.
        # A red ij can remain only if recolouring it completes an AP9.
        @lru_cache(None)
        def outer(k,i,j):
            if k==0: return T
            if k%2:
                if i==1: return -T
                return gate(outer(k,i-1,j),-E[i-1,j],outer(k-1,i-1,j))
            if j==28: return -T
            return gate(outer(k,i,j+1),-E[i,j+1],outer(k-1,i,j+1))
        for i,j in combinations(range(1,28),2):
            witness=[]
            for k in range(8):
                inner=(D(False,True,8-k,i,j-1) if k%2
                       else D(False,False,8-k,i+1,j))
                witness.append(both(outer(k,i,j),inner))
            add(-E[i,j],*witness)
        outer.cache_clear()
    D.cache_clear(); step.cache_clear()
    return cl,top,e,before

def check(cl,proof,deadline):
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

def cert(e,model):
    pos=set(model); r={ab:x in pos for ab,x in e.items()}
    mc=sum(r[a,b] and r[b,c] and r[c,d] and r[a,d] for a,b,c,d in combinations(V,4))
    ap=sum(not(r[a,i] or r[b,i] or r[b,h] or r[c,h] or r[c,g] or r[d,g] or r[d,f] or r[e,f])
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    rows=[sum(r[i,j]<<(j-i-1) for j in range(i+1,29)) for i in V]
    print("ROWS"," ".join(f"{z:x}" for z in rows),"red,MC4,AP9",sum(r.values()),mc,ap,flush=True)
    assert mc==ap==0

checked=set()
for q,sat,secs in ([(q,False,16) for q in (7,6,5,4,3,2,1)]+
                   [(q,True,19) for q in (7,6,5,4,3,2,1)]):
    if monotonic()>end-9: break
    if q in checked: continue
    cl,top,e,before=build(q,sat)
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(.2,min(secs,end-monotonic()-3)),s.interrupt);timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print("degree 6; q,saturated",q,sat,
              {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            cert(e,s.get_model()); break
        if ans is False:
            pr=s.get_proof(); result=check(cl,pr,min(end,monotonic()+26))
            ph=sha256()
            for line in pr: ph.update((line+"\n").encode())
            print("audit",result,"proof",ph.hexdigest(),flush=True)
            if result[0]=="CHECKED-EMPTY": checked.add(q)
            del pr
print("Degree 6 fully checked q:",sorted(checked),"; admissible q=1,...,7",flush=True)
```
