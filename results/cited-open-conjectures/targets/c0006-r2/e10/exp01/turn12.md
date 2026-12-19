```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

end = monotonic() + 278
V = range(1,29)
RR = list(combinations(range(16),2))
P9 = (0,8,1,7,2,6,3,5,4)
P7 = (0,6,1,5,2,4,3)
def edges(path):
    return [tuple(sorted(t)) for t in zip(path,path[1:])]
Z9,Z7 = edges(P9),edges(P7)
eight = list(combinations(range(16),8))
nine = list(combinations(range(16),9))

# For degree 16, R_0,...,R_15 are the ordered red neighbours of 28.
# The eleven blue neighbours are b_0,...,b_10; b_5,...,b_10 are 22,...,27.
# The gap of b_t is the number of R vertices preceding it.
# Precompute an exact necessary 2-SAT test on the 16 edges b_t--R_a,
# using arbitrary eight R vertices, not only the two guaranteed cliques.
def local(w):
    red = {(a,b) for a,b in RR if not (w>>a&1) and w>>b&1}
    forced = set()
    for s in nine:
        hit = {(s[a],s[b]) for a,b in Z9} & red
        assert hit
        if len(hit)==1: forced.update(hit)
    def ordered(s,g):
        k=sum(i<g for i in s)
        return s[:k]+(-1,)+s[k:]
    def incident_or_blue(s,z):
        inc=[]
        for a,b in z:
            x,y=s[a],s[b]
            if x==-1 or y==-1: inc.append(max(x,y)+1)
            elif (x,y) in red: return None
        return tuple(sorted(inc))
    table={}
    for g in range(17):
        common=set()
        for s in eight:
            inc=incident_or_blue(ordered(s,g),Z9)
            if inc is not None: common.add(inc)
        for a in range(g):
            for b in range(g,16): common.add((-(b+1),-(a+1)))
        for s in combinations(range(16),3):
            t=ordered(s,g)
            cycle=[(t[0],t[1]),(t[1],t[2]),(t[2],t[3]),(t[0],t[3])]
            if all((x,y) in forced for x,y in cycle if min(x,y)>=0):
                common.add(tuple(sorted(-max(x,y)-1 for x,y in cycle if min(x,y)<0)))
        later=set()
        for s in combinations(range(g,16),6):
            inc=incident_or_blue((-1,)+s,Z7)
            if inc is not None: later.add(inc)
        for after in (False,True):
            cl=common | (later if after else set())
            with Solver(name='m22',bootstrap_with=sorted(cl)) as s:
                if not s.solve():
                    table[g,after]=None
                    continue
                units=set()
                for v in range(1,17):
                    for sign in (-1,1):
                        if not s.solve(assumptions=[-sign*v]): units.add(sign*v)
                table[g,after]=sorted({(v,) for v in units} |
                                      {c for c in cl if len(c)>1 and
                                       not any(x in units or -x in units for x in c)})
    return red,forced,table

def build(w):
    red,forced,table=local(w)
    e={ab:i for i,ab in enumerate(combinations(V,2),1)}
    top=T=len(e)+1; cl=[[T]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*ls):
        if T not in ls and not any(-a in ls for a in ls):
            cl.append(list(dict.fromkeys(x for x in ls if x!=-T)))
    def gate(a,b,c):
        if a==T: return T
        if -T in (b,c) or b==-c: return a
        if b==T: b,c=c,b
        if c==T or b==c:
            if a==-T or a==b: return b
            if a==-b: return T
        z=var(); add(-a,z); add(-b,-c,z); add(-z,a,b); add(-z,a,c)
        return z
    def one(xs):
        add(*xs)
        for a,b in combinations(xs,2): add(-a,-b)
    E=e.copy(); add(-E[1,2]); E[1,2]=-T
    for i in range(22,28): add(-E[i,28]); E[i,28]=-T
    side={ab:var() for ab in combinations(V,2)}
    for a,b,c in combinations(V,3):
        ab,bc,ac=E[a,b],E[b,c],E[a,c]
        add(-ab,-bc,side[a,c]); add(-ac,-bc,-side[a,b]); add(-ab,-ac,-side[b,c])
    @lru_cache(None)
    def D(left,k,i,j):
        if j-i+1<k: return -T
        if k==1: return T
        if left: return gate(D(True,k,i,j-1),-E[i,j],D(False,k-1,i+1,j))
        return gate(D(False,k,i+1,j),-E[i,j],D(True,k-1,i,j-1))
    for i in range(3,21): add(-D(True,9,i,28))
    prev=-T
    for i in range(1,28):
        if i>=3:
            h=D(True,7,i,27)
            add(-prev,-E[i,28],h); add(-prev,E[i,28],-h)
        prev=gate(prev,-E[i,28],T)
    seen=-T
    for j in range(3,29):
        x,y=E[1,j],E[2,j]
        h6,h8=D(False,6,3,j),D(False,8,3,j)
        add(-h8,x); add(-h8,y); add(-seen,x,y)
        if j<28: add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
        seen=gate(seen,h6,-y)
    add(seen)
    P=[[var() for _ in range(6)] for a in range(16)]
    Q=[[var() for _ in range(17)] for t in range(5)]
    for a,row in enumerate(P):
        one(row)
        for d,x in enumerate(row):
            u=a+1+d
            add(-x,E[u,28])
            add(-x,-side[u,28] if w>>a&1 else side[u,28])
            if a:
                for h in range(d+1,6): add(-P[a-1][h],-x)
    for t,row in enumerate(Q):
        one(row)
        for g,y in enumerate(row):
            add(-y,-E[g+t+1,28])
            if t:
                for h in range(g+1,17): add(-Q[t-1][h],-y)
            if g: add(-y,*P[g-1][:t+1])
            if g<16: add(-y,*P[g][t+1:])
    # All q>=13 have already been checked. q is gap(b_0)+1.
    add(*Q[0][:12])
    for a,b in RR:
        if (a,b) in red and (a,b) not in forced: continue
        sign=1 if (a,b) in forced else -1
        for d,x in enumerate(P[a]):
            for h in range(d,6): add(-x,-P[b][h],sign*E[a+1+d,b+1+h])
    for t in range(11):
        X=[var() for a in range(16)]
        choices=enumerate(Q[t]) if t<5 else [(16,T)]
        for g,y in choices:
            cond=table[g,t>0]
            if cond is None:
                add(-y); continue
            for c in cond: add(-y,*(X[k-1] if k>0 else -X[-k-1] for k in c))
            b=g+t+1
            for a,x in enumerate(X):
                for d,z in enumerate(P[a]):
                    if t<5 and ((a<g)!=(d<=t)): continue
                    u=a+1+d
                    edge=E[min(u,b),max(u,b)]
                    add(-y,-z,-x,edge); add(-y,-z,x,-edge)
    D.cache_clear()
    print(f"word {w:04x} admissible single-b gaps",
          [[g for g in range(17) if table[g,k] is not None] for k in (False,True)],
          "vars,clauses",top,len(cl),flush=True)
    return cl,top,e,Q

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

pending={}
for w in (0xf960,0xfe20,0xfe40,0xff00):
    if monotonic()>end-10: break
    cl,top,e,Q=build(w)
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(max(1,min(31,end-monotonic()-5)),s.interrupt); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join();s.clear_interrupt()
        print(f"{w:04x}",{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            cert(e,s.get_model()); break
        if ans is False:
            pr=s.get_proof(); result=check(cl,pr,min(end,monotonic()+33))
            ph=sha256()
            for line in pr: ph.update((line+"\n").encode())
            print("audit",result,"proof",ph.hexdigest(),flush=True)
            del pr
            if result[0]=="CHECKED-EMPTY": continue
        pending[w]=(cl,top,e,Q)
else:
    for w,(base,top,e,Q) in pending.items():
        covered=[]
        for lo,hi in [(1,2),(3,5),(6,8),(9,12)]:
            if monotonic()>end-9: break
            cl=base+[Q[0][lo-1:hi]]
            with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
                timer=Timer(max(1,min(12,end-monotonic()-5)),s.interrupt); timer.start()
                try: ans=s.solve_limited(expect_interrupt=True)
                finally: timer.cancel();timer.join();s.clear_interrupt()
                print(f"{w:04x} q={lo}..{hi}",{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],flush=True)
                if ans:
                    cert(e,s.get_model()); raise SystemExit
                if ans is False:
                    pr=s.get_proof(); result=check(cl,pr,min(end,monotonic()+17))
                    print("audit",result,flush=True)
                    if result[0]=="CHECKED-EMPTY": covered.extend(range(lo,hi+1))
                    del pr
        print(f"{w:04x} checked q from splits",covered,flush=True)
        if monotonic()>end-9: break
```
