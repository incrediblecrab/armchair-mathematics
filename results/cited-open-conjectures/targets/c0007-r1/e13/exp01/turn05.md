```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Finish the s=26 projection with exactly one tight red neighbourhood.
# Name the tight-side connector w; reversing the two T-root roles covers
# choosing the other neighbourhood as tight. C[1] is the unique c red to w.
start = monotonic()
V = tuple(range(25))
T = V[:12]
C, D = V[12:17], V[17:22]
p,w,z = V[22:]
pairs = list(combinations(V,2))
idx = {e:k for k,e in enumerate(pairs)}
def id2(u,v): return idx[min(u,v),max(u,v)]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

TB=[0]*12
g=0x55295ebbc15c780
for k,(u,v) in enumerate(combinations(T,2)):
    if not (g>>k)&1:
        TB[u]|=1<<v
        TB[v]|=1<<u
five=[sum(1<<id2(u,v) for u,v in combinations(Q,2)) for Q in combinations(V,5)]
six=[sum(1<<id2(u,v) for u,v in combinations(Q,2)) for Q in combinations(V,6)]
def induced(A): return {id2(u,v) for u,v in combinations(A,2)}
HT=induced(T+C+(w,))
HO=induced(T+D+(z,))
U=induced(C+D+(p,))
spill=set(range(300))-HT-HO-U

@lru_cache(None)
def torders(i,j):
    pre=[sum(1<<u for u in range(v) if u not in (i,j) and v not in (i,j)
             and not (TB[u]^TB[v]) & ~(1<<u|1<<v)) for v in T]
    out=[]
    def visit(o,left,right,four):
        if not left:
            out.append(o)
            return
        for v in bits(left):
            if pre[v]&left: continue
            b=sum(1<<k for k,u in enumerate(o) if (TB[v]>>u)&1)
            if four&(b^(b&-b)): continue
            h=right&b
            visit(o+(v,),left^(1<<v),right|b,
                  four | (b & ((1<<max(0,h.bit_length()-1))-1)))
    visit((),4095,0,0)
    return out

ONE=301
class CN:
    def __init__(self):
        self.n=ONE
        self.cl=[[ONE]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l):
        if ONE not in l:
            self.cl.append([v for v in l if v!=-ONE])
    def card(self,l,b,op):
        b-=l.count(ONE)
        l=[x for x in l if abs(x)!=ONE]
        if (op!='ge' and b<0) or (op!='le' and b>len(l)):
            self.cl.append([])
        elif not l or (op=='ge' and b<=0) or (op=='le' and b>=len(l)):
            return
        elif b==0:
            for x in l: self.add(-x)
        elif b==len(l):
            for x in l: self.add(x)
        else:
            fn={'eq':CardEnc.equals,'ge':CardEnc.atleast,'le':CardEnc.atmost}[op]
            cn=fn(lits=l,bound=b,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,cn.nv)
            self.cl.extend(cn.clauses)

def base(i,j,eh,eu,es):
    F=CN()
    E=list(range(1,301))
    def fix(u,v,b):
        k=id2(u,v)
        x=ONE if b else -ONE
        assert E[k] in (k+1,x)
        E[k]=x
    def e(u,v): return E[id2(u,v)]
    for u,v in combinations(T,2): fix(u,v,TB[u]>>v&1)
    for K,own,other in [(C,w,z),(D,z,w)]:
        for u,v in combinations(K,2): fix(u,v,1)
        for u in K:
            for t in (i,j): fix(t,u,0)
        for t in T: fix(t,K[0],0)
        fix(own,K[0],1); fix(other,K[0],0); fix(p,K[0],1)
    for u in C: fix(u,D[0],0)
    for v in D: fix(v,C[0],0)
    for v in C:
        fix(w,v,v!=C[1])
        if v!=C[1]:
            for t in T: fix(t,v,0)
    for t in (i,j): fix(t,p,0)
    fix(w,i,0); fix(w,j,1); fix(z,i,1); fix(z,j,0)
    if es==0:
        for k in spill: fix(*pairs[k],False)

    # In a tight H the seven T-contact edges form two disjoint sets,
    # leaving a blue K5. Each side meets T at most five times.
    for t in T: F.add(-e(t,w),-e(t,C[1]))
    for u,v in combinations(T,2):
        if not TB[u]>>v&1:
            F.add(e(u,w),e(u,C[1]),e(v,w),e(v,C[1]))
    for S,n in ((HT,58),(HO,eh),(U,eu),(spill,es)):
        F.card([E[k] for k in sorted(S)],n,'eq')
    assert 58+eh+eu-37-20+es==90
    for v in V[12:]: F.card([e(t,v) for t in T],5,'le')
    for v in V:
        bound=7 if v in T and v not in (i,j) and (TB[i]^TB[j])>>v&1 else 6
        F.card([e(u,v) for u in V if u!=v],bound,'ge')
    # Within either free satellite class, first put those red to p.
    for K in (C[2:],D[1:]):
        for a,b in zip(K,K[1:]): F.add(-e(p,a),e(p,b))
    # With no spill, a p-red member of C cannot be red to all of T:
    # it makes a red triangle with p,z, whose red T-neighbours must
    # form a blue clique; z has <=5 blue T-neighbours.
    if es==0:
        for v in C[2:]: fix(p,v,1)
        fix(p,C[1],0)

    B=sum(1<<k for k,x in enumerate(E) if x==ONE)
    R=sum(1<<k for k,x in enumerate(E) if x==-ONE)
    free=((1<<300)-1)^B^R
    # Late fix() calls also need units on the old variables that appeared
    # in previously constructed cardinality/sorting clauses.
    for k in range(300):
        if E[k] in (ONE,-ONE): F.add((k+1)*(1 if E[k]==ONE else -1))
    hits=set()
    wit=[set() for _ in E]
    for q in five:
        b=q&B
        if b&(b-1): continue
        x=q&free
        if b:
            wit[b.bit_length()-1].add(x)
        else:
            hits.add(x)
            for k in bits(x): wit[k].add(x^(1<<k))
    for x in hits: F.add(*(k+1 for k in bits(x)))
    no6={q&free for q in six if not q&R}
    for x in no6: F.add(*(-k-1 for k in bits(x)))
    aux={}
    for k,L in enumerate(wit):
        if E[k]==-ONE or 0 in L: continue
        terms=[]
        accepted=set()
        for x in sorted(L,key=int.bit_count):
            y=(x-1)&x
            while y and y not in accepted: y=(y-1)&x
            if y: continue
            accepted.add(x)
            if x not in aux:
                vs=[-t-1 for t in bits(x)]
                if len(vs)==1: aux[x]=vs[0]
                else:
                    aux[x]=F.var()
                    for v in vs: F.add(-aux[x],v)
            terms.append(aux[x])
        F.add(-E[k],*terms)
    return F,E

def ordering(F,E,i,j):
    ov=[F.var() for _ in pairs]
    def o(a,b): return ov[id2(a,b)]*(1 if a<b else -1)
    for a,b,c in combinations(V,3):
        F.add(-o(a,b),-o(b,c),o(a,c))
        F.add(o(a,b),o(b,c),-o(a,c))
    sels=[]
    for O in torders(i,j):
        q=F.var(); sels.append(q)
        for a,b in zip(O,O[1:]): F.add(-q,o(a,b))
    F.add(*sels)
    d={}
    for a in V:
        for b in V:
            if a==b: continue
            e=E[id2(a,b)]
            if e==-ONE: continue
            if e==ONE: d[a,b]=o(a,b)
            else:
                q=F.var(); d[a,b]=q
                F.add(-e,-o(a,b),q); F.add(-q,e); F.add(-q,o(a,b))
    prev=d
    for level in range(2,6):
        nxt={k:(-ONE if level==5 else F.var()) for k in d}
        for (u,v),cell in d.items():
            for h in V:
                if h==u or h==v: continue
                other=(h,v) if level%2==0 else (u,h)
                if other not in prev: continue
                F.add(-prev[other], -(o(h,u) if level%2==0 else o(v,h)),
                      -cell,nxt[u,v])
        prev=nxt
    return ov

def solve(F,sec):
    with Solver(name='g4',bootstrap_with=F.cl,with_proof=True) as S:
        timer=Timer(sec,S.interrupt); timer.start()
        try:
            a=S.solve_limited(expect_interrupt=True)
            return a,(S.get_model() if a else S.get_proof() if a is False else None)
        finally:
            timer.cancel(); timer.join()

def check(F,proof,deadline):
    # Independent solver, propagation only. Keeping deleted clauses is
    # sound for RUP. An empty trace still needs a checked contradiction.
    with Solver(name='m22',bootstrap_with=F.cl) as P:
        n=0
        for line in (proof or [])+['0']:
            if line.startswith('d'): continue
            if monotonic()>deadline: return 'check-timeout',n
            data=list(map(int,line.split()))
            assert data[-1]==0
            c=data[:-1]
            ok,_=P.propagate(assumptions=[-x for x in c])
            if ok: return 'non-RUP',n
            n+=1
            if not c: return 'checked',n
            P.add_clause(c)

roles=[(1,5),(5,1),(1,9),(9,1),(8,5),(5,8)]
cases=[(i,j,eh,eu,es) for i,j in roles for eh,eu,es in
       ((59,29,1),(59,30,0),(60,29,0))]
stats=Counter()
for n,case in enumerate(cases):
    i,j,eh,eu,es=case
    left=282-(monotonic()-start)
    if left<3:
        print("not run:",cases[n:],flush=True); break
    F,E=base(*case)
    a,res=solve(F,min(1.5,max(.15,left/(len(cases)-n)/5)))
    phase='unordered'
    if a is not False:
        ov=ordering(F,E,i,j)
        a,res=solve(F,max(.3,min(18,(left-2)/(len(cases)-n)-.8)))
        phase='shared order'
    if a is False:
        status,lines=check(F,res,min(start+286,monotonic()+3))
        print(case,phase,"UNSAT",status,lines,flush=True)
        stats[phase,status]+=1
    elif a is None:
        print(case,'UNKNOWN',flush=True); stats['unknown']+=1
    else:
        model=set(res)
        O=sorted(V,key=lambda v:sum((ov[id2(v,u)] if u<v else -ov[id2(v,u)]) in model
                                    for u in V if u!=v))
        def blue(a,b): return E[id2(a,b)] in model
        nr=sum(all(not blue(a,b) for a,b in combinations(q,2)) for q in combinations(O,5))
        na=sum(blue(a,f) and blue(b,f) and blue(b,e) and blue(c,e) and blue(c,d)
               for a,b,c,d,e,f in combinations(O,6))
        assert nr==na==0 and sum(blue(a,b) for a,b in pairs)==90
        print("CERTIFIED",case,hex(sum((not blue(a,b))<<t for t,(a,b) in enumerate(combinations(O,2)))),
              "red K5",nr,"blue AP6",na,flush=True)
        break
print("totals",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
```
