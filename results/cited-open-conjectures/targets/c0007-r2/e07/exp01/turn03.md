```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

reps = [0x55295ebbc1a0570, 0x55295ebbc1e0570, 0x55295ebbc1e0470,
        0x24c607cfae1c01f0, 0x5aa8aaafc156780]

# W=0..11 is the common red side of the regular red pair 12,13.
# X,Y have four members each, red to just 12 or just 13; Z is blue to both.
def instance(mask, budget):
    W = range(12)
    T = range(12,25)
    X,Y,Z = range(14,18),range(18,22),range(22,25)
    p = IDPool()
    E = {}
    base = []
    for i,(a,b) in enumerate(combinations(W,2)):
        E[a,b] = bool(mask >> i & 1)
    for w in W:
        E[w,12] = E[w,13] = True
    E[12,13] = True
    for t in range(14,25):
        E[12,t], E[13,t] = t in X, t in Y
    for a,b in combinations(range(25),2):
        if (a,b) not in E:
            E[a,b] = p.id()
    def e(a,b):
        return E[min(a,b),max(a,b)]
    def neg(v):
        return not v if type(v) is bool else -v
    def clause(q):
        q = list(q)
        if not any(v is True for v in q):
            base.append([v for v in q if v is not False])
    def card(q,k,atleast,guard=()):
        q=list(q)
        k -= sum(i is True for i in q)
        q=[i for i in q if type(i) is not bool]
        if (k<=0 if atleast else k>=len(q)):
            return
        if (k>len(q) if atleast else k<0):
            clause(guard)
            return
        enc=(CardEnc.atleast if atleast else CardEnc.atmost)(q,bound=k,vpool=p)
        for c in enc.clauses:
            clause([*guard,*c])
    def both(u,v):
        if u is False or v is False: return False
        if u is True: return v
        if v is True: return u
        t=p.id()
        base.extend([[-t,u],[-t,v],[t,-u,-v]])
        return t
    # Lexicographically sort equal-type outsider columns on their W bits.
    # Equal columns need not be ordered on any other bits.
    for group in (X,Y,Z):
        for a,b in zip(group,group[1:]):
            eq=True
            for w in W:
                u,v=e(w,a),e(w,b)
                clause([neg(eq),-u,v])
                t=p.id()
                clause([neg(eq),u,v,t])
                clause([neg(eq),-u,-v,t])
                eq=t
    D=[]
    for a in range(25):
        ds=[] if a in (12,13) else [p.id() for _ in range(budget)]
        for l,r in zip(ds,ds[1:]):
            base.append([-r,l])
        D+=ds
        q=[e(a,b) for b in range(25) if a!=b]+ds
        card(q,17,True)
        card(q,17,False)
    card(D,budget,False)
    card(D,budget,True)
    for k,isred in ((5,True),(6,False)):
        for S in combinations(range(25),k):
            edges=(e(a,b) for a,b in combinations(S,2))
            clause((neg(u) for u in edges) if isred else edges)
    # f(13)=36 on T and f(12)=28 on every one-vertex deletion of T.
    for S in [tuple(T),*(tuple(v for v in T if v!=t) for t in T)]:
        card((e(a,b) for a,b in combinations(S,2)), (len(S)-4)*(len(S)-5)//2,True)
    # Common red sides of red pairs are triangle-free ordered avoiders,
    # thus of size <=12 and maximum red degree <=5. In particular for
    # every red triangle wholly in T, at most five W vertices see all three.
    for a,b in combinations(range(25),2):
        ab=e(a,b)
        if ab is False: continue
        if a in T and b in T:
            joint={w:both(e(a,w),e(b,w)) for w in W}
            for c in T:
                if c<=b or e(a,c) is False or e(b,c) is False: continue
                card((both(joint[w],e(c,w)) for w in W),5,False,
                     [neg(ab),neg(e(a,c)),neg(e(b,c))])
        else:
            card((both(e(a,v),e(b,v)) for v in range(25) if v!=a and v!=b),
                 12,False,[neg(ab)])
    return base,E

def solve(base,secs):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(secs,s.interrupt)
        clock.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
        if ans is False:
            proof=s.get_proof()
        elif ans:
            return "SAT-relaxation",set(v for v in s.get_model() if v>0)
        else:
            return "unknown",s.accum_stats()["conflicts"]
    with Solver(name="m22",bootstrap_with=base) as check:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            assert not check.propagate(assumptions=[-v for v in q])[0]
            check.add_clause(q)
            n+=1
        assert not check.propagate()[0]
    return "RUP-UNSAT",n

for deficit in (1,5):
    for m in reps:
        tic=monotonic()
        base,E=instance(m,deficit)
        ans,data=solve(base,12)
        if ans=="SAT-relaxation":
            graph=sum(1<<i for i,edge in enumerate(combinations(range(25),2))
                      if (E[edge] if type(E[edge]) is bool else E[edge] in data))
            data=hex(graph)
        print("deficit",deficit,"12-side",hex(m),ans,data,"seconds",round(monotonic()-tic,2),flush=True)
```
