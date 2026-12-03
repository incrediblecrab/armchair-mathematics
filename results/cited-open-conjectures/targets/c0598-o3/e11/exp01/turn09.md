```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter, OrderedDict
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def mask(it): return sum(1 << i for i in set(it))
def add(h,t): return tuple(a | ((t>>i & 1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle = tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j & 1)<<k for k,(i,j) in enumerate(cb(S,2)))

b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]): h[i]|=1<<j; h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))

def groups(u,cols,S):
    a=[u]
    for i in S: a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a

@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n: return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad: u &= ~g[a]
    return tuple(T[i] for i in bits(u))

class Core:
    def var(self):
        self.top+=1
        return self.top

    def __init__(self,h,req):
        self.s=Solver(name="g4"); put=self.s.add_clause
        self.top=0
        self.h=h; n=self.n=len(h); T=self.T=traces(h); nt=len(T)
        self.tv={t:self.var() for t in T}
        U=(1<<nt)-1
        cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
        ok=[[U]*nt for _ in range(2)]
        for S in cb(range(n),4):
            k=key(h,S)
            if k not in b2[0] and k not in b2[1]: continue
            g=groups(U,cols,S)
            for e in range(2):
                f=[0]*16
                for a,b in b2[e].get(k,()): f[a]|=g[b]
                for a,v in enumerate(f):
                    if v:
                        for i in bits(g[a]): ok[e][i]&=~v
        for i,t in enumerate(T):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):
                put([-self.tv[t],-self.tv[T[j]]])
        pin=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
        R=self.R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1]))]
        C=self.C=list(cr(range(n),3)); idx=self.idx={c:i for i,c in enumerate(C)}
        nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
        M=self.M=[tuple(sorted({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))})) for c in C]
        full=(1<<(n+nt))-1
        W=self.W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
        sv=self.sv=[{r:self.var() for r in bits(w)} for w in W]
        for c,r in req: put([sv[idx[c]][r]])
        for row in sv:
            put(list(row.values()))
            for r,v in row.items():
                if r>=n: put([-v,self.tv[T[r-n]]])
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d: continue
                for r,v in sv[c].items():
                    a=W[d]&R[r]
                    if a not in aux:
                        if a.bit_count()==1: aux[a]=row[a.bit_length()-1]
                        else:
                            aux[a]=self.var()
                            put([-aux[a]]+[row[j] for j in bits(a)])
                    put([-v,aux[a]])
        for j,c in enumerate(C):
            if len(set(c))!=3: continue
            A=mask(c)
            if any(h[i]&A for i in c): continue
            bb=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<k)] for k in c]
            for B in product(*bb):
                b=mask(B)
                if any(h[i]&b for i in B): continue
                for r,v in sv[j].items():
                    if ((h[r] if r<n else T[r-n])&b).bit_count()==2: put([-v])
            for k in range(3):
                for i,l in product(bb[(k+1)%3],bb[(k+2)%3]):
                    if h[i]>>l&1: continue
                    b=(1<<i)|(1<<l)
                    options=[(a,t) for a,t in enumerate(T) if t&A==A^(1<<c[k]) and not t&b]
                    for r,v in sv[j].items():
                        d=2-((h[r] if r<n else T[r-n])&b).bit_count()
                        if d not in (0,1): continue
                        for a,t in options:
                            if (t>>r&1)==d if r<n else not (ok[1-d][r-n]>>a&1):
                                put([-v,-self.tv[t]])

    def projections(self,p,t):
        # Independent child solver. Proxies encode EXACT projections of
        # realizations and winning states; the chosen pin is allowed to be
        # a different actual vertex for every queried winning state.
        n=p.n; pref=(1<<n)-1; ti={q:i for i,q in enumerate(p.T)}
        mp=list(range(n))+[n+ti[t]]+[n+ti[q&pref] for q in self.T]
        pairs=[]
        def proxy(parent,vs):
            z=self.var()
            self.s.add_clause([-z]+vs)
            for v in vs: self.s.add_clause([z,-v])
            pairs.append((z,parent))
        for q,pv in p.tv.items():
            if q!=t: proxy(pv,[self.tv[w] for w in (q,q+(1<<n)) if w in self.tv])
        sep=len(pairs)
        for c,row in zip(p.C,p.sv):
            buckets={r:[] for r in row}
            for r,v in self.sv[self.idx[c]].items(): buckets[mp[r]].append(v)
            for r,pv in row.items(): proxy(pv,buckets[r])
        return pairs,sep

def run(y,extra,seconds):
    start=monotonic(); h=add(add(cycle,42),64+y)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7)]
    if extra:
        t,c=extra
        req.append((c,len(h))); h=add(h,t)
    p=Core(h,req); n=p.n
    ds={(d,p.W[d]&p.R[r]) for c,r in req for d in p.M[p.idx[c]]}
    ds.update(enumerate(p.W))
    ds=sorted(ds,key=lambda z:(z[1].bit_count(),z[0],z[1]))
    cache=OrderedDict(); ever=set(); failed=set(); basic_pass=set(); stats=Counter()
    def child(t):
        if t not in cache:
            if len(cache)>=9:
                _,(q,_,_)=cache.popitem(last=False); q.s.delete()
            q=Core(add(h,t),req); pairs,sep=q.projections(p,t)
            cache[t]=(q,pairs,sep); ever.add(t)
        cache.move_to_end(t)
        return cache[t]
    rounds=0; status="budget"
    while monotonic()-start<seconds:
        p.s.conf_budget(18000)
        res=p.s.solve_limited()
        if res is not True:
            status="UNSAT" if res is False else "parent conflict limit";break
        model=set(x for x in p.s.get_model() if x>0)
        # A true parent state must have SOME winning actual vertex. Test
        # especially states witnessing narrow response/opening demands.
        score={}
        for d,a in ds:
            opts=[r for r in bits(a) if p.sv[d][r] in model]
            assert opts
            if min(opts)<n: continue
            for r in opts:
                z=(d,r)
                score[z]=score.get(z,0)+1/(len(opts)*a.bit_count())
        for d,row in enumerate(p.sv):
            for r,v in row.items():
                if r>=n and v in model: score.setdefault((d,r),0)
        ranked=sorted(score,key=lambda z:(-score[z],z))
        cuts=0
        for d,r in ranked:
            if monotonic()-start>=seconds: break
            c=p.C[d];t=p.T[r-n];lit=p.sv[d][r]
            q,proxies,sep=child(t)
            pointed=q.sv[q.idx[c]][n]
            if (d,r) not in basic_pass:
                stats["unconditioned"]+=1
                if not q.s.solve(assumptions=[pointed]):
                    p.s.add_clause([-lit]);failed.add((d,r));stats["unit"]+=1;cuts+=1
                    continue
                basic_pass.add((d,r))
            # Try types alone before adding the old winning-state assignment.
            # An UNSAT core gives a necessary clause for the master, valid
            # even if a different robber representative is used next time.
            for level,pairs in enumerate((proxies[:sep],proxies)):
                assumptions=[pointed]
                back={pointed:lit}
                for z,v in pairs:
                    a,b=(z,v) if v in model else (-z,-v)
                    assumptions.append(a);back[a]=b
                q.s.conf_budget(3000)
                ans=q.s.solve_limited(assumptions=assumptions)
                stats["query"+str(level)]+=1
                if ans is False:
                    conflict=q.s.get_core() or []
                    pref=[-p.tv[t]] if pointed not in conflict else []
                    cl=list(dict.fromkeys(pref+[-back[a] for a in conflict]))
                    assert all((abs(l) in model)!=(l>0) for l in cl)
                    p.s.add_clause(cl)
                    stats["cut"+str(level)]+=1;cuts+=1
                    if len(cl)==1:stats["projected unit"]+=1
                    break
            if cuts>=5:break
        rounds+=1
        if not cuts and monotonic()-start<seconds:
            status="all selected pointed lifts checked (see query limits)";break
    print("y",y,"extra",extra,"status",status,"models",rounds,"different lifted types",len(ever),
          "stats",dict(stats),"first individually refuted",
          [(p.C[d],p.T[r-n]) for d,r in sorted(failed)[:12]],
          "seconds",round(monotonic()-start,1),flush=True)
    for q,_,_ in cache.values():q.s.delete()
    p.s.delete()

for y,t,c,sec in [(0,None,None,35),(21,None,None,35),
                  (0,128,(0,1,6),30),(0,164,(0,1,6),30),
                  (21,162,(0,2,3),28),(21,178,(0,2,3),28),
                  (21,226,(0,2,3),28),(21,242,(0,2,3),28)]:
    run(y,None if t is None else (t,c),sec)
```
