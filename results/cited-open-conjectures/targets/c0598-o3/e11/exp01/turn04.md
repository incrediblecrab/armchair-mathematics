```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def m(xs): return sum(1<<i for i in set(xs))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(m(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<b for b,(i,j) in enumerate(cb(S,2)))

bad1={}; bad2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]):
        h[i]|=1<<j; h[j]|=1<<i
    bad1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    bad2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))

def groups(u,cols,S):
    a=[u]
    for i in S: a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a

@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n: return (0,)
    old=traces(tuple(a% (1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[m(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=bad1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad: u &= ~g[a]
    return tuple(T[i] for i in bits(u))

class Core:
    def __init__(self,h,solver,top,guard=None):
        self.h=h; n=self.n=len(h); self.T=T=traces(h); nt=len(T)
        def var():
            top[0]+=1
            return top[0]
        put=solver.add_clause
        self.tv={t:var() for t in T}
        U=(1<<nt)-1
        cols=[m(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
        ok=[[U]*nt for _ in range(2)]
        for S in cb(range(n),4):
            k=key(h,S)
            if k not in bad2[0] and k not in bad2[1]: continue
            g=groups(U,cols,S)
            for e in range(2):
                f=[0]*16
                for a,b in bad2[e].get(k,()): f[a]|=g[b]
                for a,v in enumerate(f):
                    if v:
                        for i in bits(g[a]): ok[e][i]&=~v
        for i,t in enumerate(T):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):
                put([-self.tv[t],-self.tv[T[j]]])
        pin=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
        R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1]))]
        C=list(cr(range(n),3)); self.C=C
        idx={c:i for i,c in enumerate(C)}; self.idx=idx
        nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
        M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))}) for c in C]
        full=(1<<(n+nt))-1
        W=[full&~(pin[a]|pin[b]|pin[c]) for a,b,c in C]
        self.sv=sv=[{r:var() for r in bits(w)} for w in W]
        for row in sv:
            put(([-guard] if guard else [])+list(row.values()))
            for r,v in row.items():
                if r>=n: put([-v,self.tv[T[r-n]]])
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d: continue
                for r,v in sv[c].items():
                    opts=W[d]&R[r]
                    if opts not in aux:
                        if opts.bit_count()==1: aux[opts]=row[opts.bit_length()-1]
                        else:
                            aux[opts]=var()
                            put([-aux[opts]]+[row[j] for j in bits(opts)])
                    put([-v,aux[opts]])
        self.W=W; self.M=M; self.R=R

    def link(self,p,t,s):
        # If t is realized, name one actual vertex of this type as the new pin.
        # The full set of realized types and the projections of winning states
        # on each old cop triple are then exactly the old sets, not just subsets.
        n=p.n; guard=p.tv[t]; pref=(1<<n)-1; put=s.add_clause
        def equivalence(parent,children):
            for v in children: put([-guard,-v,parent])
            put([-guard,-parent]+children)
        ti={q:i for i,q in enumerate(p.T)}
        proj={q:[] for q in p.T}
        for v in self.T: proj[v&pref].append(self.tv[v])
        for q,a in proj.items():
            if q!=t: equivalence(p.tv[q],a)
        ids=list(range(n))+[n+ti[t]]+[n+ti[q&pref] for q in self.T]
        for j,c in enumerate(p.C):
            d=self.idx[c]
            proj={r:[] for r in p.sv[j]}
            for r,v in self.sv[d].items(): proj[ids[r]].append(v)
            for r,a in proj.items(): equivalence(p.sv[j][r],a)

def run(x,y,seconds=16,maxlift=14):
    start=monotonic(); h=add(add(cycle,x),64+y)
    required=[((1,2,3),5),((0,2,4),6),((1,3,5),7)]
    with Solver(name='g4') as s:
        top=[0]; p=Core(h,s,top)
        ds=[]
        for c,r in required:
            j=p.idx[c]; s.add_clause([p.sv[j][r]])
            for d in p.M[j]:
                a=p.W[d]&p.R[r]
                if not a&255: ds.append((a.bit_count(),p.C[d],tuple(p.T[i-8] for i in bits(a))))
        ds=sorted(set(ds))
        lifted=[]
        while True:
            s.conf_budget(18000)
            res=s.solve_limited()
            if res is not True:
                print((x,y),"UNSAT" if res is False else "undecided (conflict limit)",
                      "conditioned masks",lifted,"vars",top[0],"sec",round(monotonic()-start,2),flush=True)
                return
            model={i for i in s.get_model() if i>0}
            if len(lifted)>=maxlift or monotonic()-start>=seconds:
                print((x,y),"SAT relaxation","conditioned masks",lifted,
                      "selected types",sum(v in model for v in p.tv.values()),"sec",round(monotonic()-start,2),flush=True)
                return
            # First cover the smallest mandatory robber-reply disjunctions.
            # Prefer a type currently used, with small trace and many appearances.
            score={}
            for size,c,opts in ds:
                active=[t for t in opts if p.tv[t] in model]
                assert active
                for t in active:
                    if t not in lifted:
                        score[t]=score.get(t,0)+1/(len(active)*size)
            pool=[t for t in p.T if p.tv[t] in model and t not in lifted]
            if not pool:
                print((x,y),"all selected types already lifted",lifted,flush=True)
                return
            t=max(pool,key=lambda t:(score.get(t,0),-t.bit_count(),-t))
            ch=Core(add(h,t),s,top,guard=p.tv[t])
            ch.link(p,t,s)
            lifted.append(t)

for x,Y in [(34,[5,17,21]),(40,[17,20,21]),(42,[0,5,17,20,21])]:
    for y in Y: run(x,y)
```
