```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pysat.solvers import Solver

X=tuple(range(4)); Y=tuple(range(4,8)); P,Q=8,9
V=tuple(range(10))
orbits=((0,4),(0,5),(0,6),(2,4),(2,6))
types=((None,None),(0,0),(0,1),(1,0),(1,1))
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z
def crosses(L,R,u,v):
    return bool((L>>u)&(R>>v)&1)
def mask(es,B):
    return sum(B[e] for e in es)

# Exact cut enumeration plus an independent RUP check for any cut queries
# not already refuted by cardinality saturation and positive cut clauses.
class Sector:
    def __init__(self,en,ex,a,b):
        self.en,self.ex=en,ex
        E={(0,4),(1,5)}|{(u,v) for T in (X,Y) for u in T for v in T if u!=v}
        E|={(u,v) for u in Y for v in X}
        E|={(P,u) for u in X}|{(u,P) for u in X}|{(Q,u) for u in Y}|{(u,Q) for u in Y}
        if a==1: E|={(Q,u) for u in X}
        if b==0: E|={(u,P) for u in Y}
        E=self.E=sorted(E); B=self.B={e:1<<j for j,e in enumerate(E)}
        self.fix=B[0,4]|B[1,5]
        self.H=mask([e for e in E if e[0] in (*Y,Q) and e[1] in (*X,P)],B)
        self.marg=[]
        for u in V:
            out=3 if u in X else 4 if u in Y else 1+int(u==Q and a is not None)
            inc=4 if u in X else 3 if u in Y else 1+int(u==P and a is not None)
            self.marg.extend([(mask([e for e in E if e[0]==u],B),out-int(u==ex)),
                              (mask([e for e in E if e[1]==u],B),inc-int(u==en))])
        if a is not None:
            self.marg.extend([(mask([e for e in E if e[0]==Q and e[1] in X],B),a),
                              (mask([e for e in E if e[0] in Y and e[1]==P],B),1-b)])
        self.first={(ex,P),(ex,Q)}
        self.last={(P,en),(Q,en)}
        self.full=self.first|self.last|{(P,Q),(Q,P),(ex,en)}
        self.parts=[]
        req=set()
        for d in range(3):
            for S in combinations(V,d):
                live=1023^sum(1<<u for u in S)
                L=(live-1)&live
                while L:
                    R=live^L
                    Z=sum(B[u,v] for u,v in E if crosses(L,R,u,v))
                    self.parts.append((d,L,R,Z))
                    if not Z&self.fix and not any(crosses(L,R,u,v) for u,v in self.full):
                        req.add(Z)
                    L=(L-1)&live
        self.req=[]
        for z in sorted(req,key=lambda z:(z.bit_count(),z)):
            if not any(w&z==w for w in self.req): self.req.append(z)
        cls=[[j+1] for j in bits(self.fix)]
        for m,k in self.marg:
            lits=[j+1 for j in bits(m)]
            assert 0<=k<=len(lits)
            cls.extend([-p for p in t] for t in combinations(lits,k+1))
            cls.extend(list(t) for t in combinations(lits,len(lits)-k+1))
        cls.extend([j+1 for j in bits(z)] for z in self.req)
        self.cnf=cls

    def possible(self,on,off):
        pos=self.fix|on; neg=off
        while not pos&neg:
            prev=(pos,neg)
            for m,k in self.marg:
                have=(m&pos).bit_count(); avail=m&~neg
                if have>k or avail.bit_count()<k: return False
                if have==k: neg|=m&~pos
                if avail.bit_count()==k: pos|=avail
            for z in self.req:
                if z&pos: continue
                choices=z&~neg
                if not choices: return False
                if not choices&(choices-1): pos|=choices
            if prev==(pos,neg): return True
        return False

    def check(self,kind,forced=()):
        qs=set()
        for d,L,R,z in self.parts:
            if z&self.fix: continue
            if kind in ('qp','pq'):
                u,v=(Q,P) if kind=='qp' else (P,Q)
                if d==0 and crosses(L,R,u,v): qs.add((0,z))
                continue
            if not z&self.H: continue
            modes=((2,self.full),(1,self.first|set(forced)),(1,self.last|set(forced)),(0,()))
            if any(d<=cap and not any(crosses(L,R,u,v) for u,v in F) for cap,F in modes):
                for i in bits(z&self.H):
                    e=1<<i
                    qs.add((e,z^e))
        surv=sorted((on,off) for on,off in qs if self.possible(on,off))
        if not surv: return False,(len(qs),0,0),None
        cnf=list(self.cnf)
        switches=[]
        for on,off in surv:
            t=len(self.E)+1+len(switches)
            switches.append(t)
            cnf.extend([[-t,j+1] for j in bits(on)])
            cnf.extend([[-t,-j-1] for j in bits(off)])
        cnf.append(switches)
        with Solver(name='g4',bootstrap_with=cnf,with_proof=True) as so:
            ok=so.solve()
            if ok:
                model={p for p in so.get_model() if p>0}
                edges=[e for j,e in enumerate(self.E) if j+1 in model]
                query=surv[next(i for i,t in enumerate(switches) if t in model)]
                example=([sum(1<<v for u,v in edges if u==w) for w in V],
                         [self.E[i] for i in bits(query[0])])
                return True,(len(qs),len(surv),0),example
            proof=so.get_proof() or []
        # Ignore DRUP deletions: a stronger clause database still suffices for RUP.
        checked=0
        with Solver(name='g3',bootstrap_with=cnf) as ck:
            empty=False
            for line in proof:
                if line.startswith('d'): continue
                cl=list(map(int,line.split()))
                assert cl.pop()==0
                assert not ck.propagate(assumptions=[-p for p in cl])[0],(kind,cl)
                ck.add_clause(cl)
                checked+=1
                empty |= not cl
            if not empty: assert not ck.propagate()[0]
        return False,(len(qs),len(surv),checked),None

# First establish which directed gate-to-gate paths every intact sector supplies.
# With one exterior deletion, at least one exterior sector remains intact.
forced={(Q,P),(P,Q)}
succ={}; stats={}; dig=sha256()
for a,b in types:
    for en,ex in orbits:
        inst=Sector(en,ex,a,b)
        for tag,e in [('qp',(Q,P)),('pq',(P,Q))]:
            ok,nums,example=inst.check(tag)
            if ok: forced.discard(e)
            succ[a,b,en,ex,tag]=ok
            stats[a,b,en,ex,tag]=nums
            dig.update(repr((a,b,en,ex,tag,ok,nums,example)).encode())
for a,b in types:
    print("gate gaps",a,b,[(succ[a,b,en,ex,'qp'],succ[a,b,en,ex,'pq']) for en,ex in orbits],flush=True)
print("universal gate transfers",sorted(forced),flush=True)

for a,b in types:
    for en,ex in orbits:
        inst=Sector(en,ex,a,b)
        ok,nums,example=inst.check('heavy',forced)
        stats[a,b,en,ex,'heavy']=nums
        dig.update(repr((a,b,en,ex,'heavy',ok,nums,example)).encode())
        print("heavy cut possible",a,b,en,ex,ok,"distinct cuts, propagation survivors, checked RUP",
              nums,"example",example,flush=True)
for t in ('qp','pq','heavy'):
    print(t,"totals",tuple(sum(v[i] for k,v in stats.items() if k[-1]==t) for i in range(3)))
print("audit",dig.hexdigest())
```
