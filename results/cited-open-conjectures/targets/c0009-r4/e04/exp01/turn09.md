```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195, Minisat22
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool

start = monotonic()
deadline = start + 255
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P, tuple(9-i for i in P))

# Previously 157 positions with (inside,outside)=(7,9) survived
# the 24-vertex projection. Keep the two large red cliques of GOOD
# vertices too. H is the outside K9, K is the inside K7. Every
# noncommon vertex sees H. Thus Z, those missing K, is the ENTIRE
# exceptional set. There are exactly 6 or 7 Z. The remaining 16 or
# 15 vertices split into red cliques A+a and B+b (lowercase anchors).
def kgword(g):
    return ''.join('Z'*g.count(i)+('K' if i<7 else '') for i in range(8))

@lru_cache(None)
def smallok(g):
    t = kgword(g)
    z = [i for i,c in enumerate(t) if c=='Z']
    e = {xy:k for k,xy in enumerate(combinations(z,2),1)}
    cs = set()
    for s in combinations(range(len(t)),10):
        for pat in paths:
            p = [s[h] for h in pat]
            cl = tuple(sorted(e[min(x,y),max(x,y)] for x,y in zip(p,p[1:])
                              if t[x]==t[y]=='Z'))
            if not cl: return False
            cs.add(cl)
    for s in combinations(z,5):
        cs.add(tuple(-e[min(s[i-1],s[i]),max(s[i-1],s[i])] for i in range(5)))
    with Minisat22(bootstrap_with=cs) as sol:
        return sol.solve()

words={0:{()}}
for m in range(1,9):
    old=words[m-1]
    words[m]={g for w in old for h in range(w[-1] if w else 0,8)
              for g in [w+(h,)]
              if all(g[:i]+g[i+1:] in old for i in range(m-1)) and smallok(g)}
assert [len(words[m]) for m in (6,7,8)]==[5,2,0]

def merge(h,z):
    for idx in combinations(range(h+z),h):
        idx=set(idx)
        yield ''.join('H' if i in idx else 'Z' for i in range(h+z))

def allbases(m):
    out=set()
    for g in words[m]:
        w=kgword(g)
        for i in range(w.index('K')+1):
            for j in range(w.rindex('K')+1,len(w)+1):
                for h in range(10):
                    for left in merge(h,i):
                        for right in merge(9-h,len(w)-j):
                            out.add(left+'a'+w[i:j]+'b'+right)
    return sorted(out)

class Graph:
    def __init__(self,n):
        self.n=n; self.s=s=Cadical195()
        ee=list(combinations(range(n),2))
        self.e=e={xy:k for k,xy in enumerate(ee,1)}
        self.pool=p=IDPool(start_from=len(ee)+1)
        W={(i,j):p.id() for i,j in ee if j-i>=2}
        for i,h,j in combinations(range(n),3):
            s.add_clause([-e[i,h],-e[h,j],W[i,j]])
            if h-i>=2 and j-h>=2: s.add_clause([-W[i,h],-W[h,j],-e[i,j]])
        L,R={},{}
        for width in range(1,n):
            for i in range(n-width):
                j=i+width
                for d,o,lo in ((L,R,True),(R,L,False)):
                    same=(i,j-1) if lo else (i+1,j)
                    flip=(i+1,j) if lo else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [p.id()]
                        if rhs: d[i,j,k]=rhs[0]
                        if (*same,k) in d: s.add_clause([-d[*same,k],*rhs])
                        if k==2: s.add_clause([e[i,j],*rhs])
                        elif (*flip,k-1) in o: s.add_clause([e[i,j],-o[*flip,k-1],*rhs])

graphs={}
answers={}
stats=Counter()

def certificate(B):
    n=len(B)
    @lru_cache(None)
    def f(i,j,low,k):
        if not k: return 1
        if j-i<=k: return 0
        if low: return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in combinations(range(n),2) if not B[i,j])
                 for side in (False,True))+(int(((A@A@A@A)*A).sum()),)

def test(t,budget=1000):
    if t in answers: return answers[t]
    n=len(t)
    if n not in graphs: graphs[n]=Graph(n)
    o=graphs[n]; s=o.s
    a,b=t.index('a'),t.index('b')
    g=o.pool.id()
    def e(i,j): return o.e[min(i,j),max(i,j)]
    def clause(c): s.add_clause([-g,*c])
    by={h:[i for i,c in enumerate(t) if c==h] for h in 'KHZAB'}
    units=[g,e(a,b)]
    for h in 'KH':
        for x in by[h]: units.extend((e(a,x),e(b,x)))
    cliques=[by['K'],by['H'],[a]+by['A'],[b]+by['B']]
    for C in cliques:
        units.extend(-e(x,y) for x,y in combinations(C,2))
        if len(C)==9:
            for z in range(n):
                if z in C: continue
                q=sorted(C+[z])
                for pat in paths:
                    path=[q[i] for i in pat]
                    clause([e(x,y) for x,y in zip(path,path[1:]) if z in (x,y)])
    for z in by['Z']:
        units.extend(-e(z,h) for h in by['K'])
        clause([-e(a,z),-e(b,z)])
    for typ in 'AB':
        for x in by[typ]:
            inside=a<x<b
            own=by['K'] if inside else by['H']
            other=by['H'] if inside else by['K']
            # Inside order starts at a, outside order starts at b.
            rank=lambda y: (y-(a if inside else b))%n
            later=(typ=='A')==inside
            ok=[h for h in own if (rank(h)>rank(x))==later]
            clause([e(x,h) for h in ok])
            clause([e(x,h) for h in other])
            units.extend(-e(x,h) for h in own if h not in ok)
    if n==40:
        for x in range(n):
            xs=[e(x,y) for y in range(n) if x!=y]
            for c in CardEnc.atmost(xs,bound=27,vpool=o.pool,
                                    encoding=EncType.seqcounter).clauses: clause(c)
            if x in (a,b):
                for c in CardEnc.atleast(xs,bound=25,vpool=o.pool,
                                         encoding=EncType.seqcounter).clauses: clause(c)
    s.conf_budget(budget)
    ans=s.solve_limited(assumptions=units)
    if ans and n==40:
        model=set(s.get_model())
        B=np.zeros((n,n),bool)
        for (i,j),v in o.e.items(): B[i,j]=B[j,i]=v in model
        cnt=certificate(B)
        assert cnt==(0,0,0)
        print("WITNESS (7,9 common), anchors",a,b,"full symmetric blue masks",
              [sum(1<<j for j in range(n) if B[i,j]) for i in range(n)],
              "certificate",cnt,flush=True)
        raise SystemExit
    s.add_clause([-g])
    if ans is not None: answers[t]=ans
    stats["graph "+str(ans)]+=1
    return ans

def insert(t,gaps,typ):
    counts=Counter(gaps)
    return ''.join(typ*counts[i]+x for i,x in enumerate(t+' '))[:-1]

positions={(u,v) for u,v in combinations(range(40),2)
           if u+v<=39 and v-u-1>=7 and 39-v+u>=9}
possible=set()
undecided=set()
work=[]
for m in (6,7):
    bases=allbases(m)
    print("exceptions",m,"exact base templates",len(bases),flush=True)
    for t in bases:
        a,b=t.index('a'),t.index('b')
        fits={uv for uv in positions if uv[0]>=a and uv[1]-uv[0]>=b-a
              and 39-uv[1]>=len(t)-1-b}
        if fits: work.append((t,m,fits))
# Check all independent base queries before spending time extending one.
live=[]
for t,m,fit in work:
    z=test(t,3500)
    if z is None: undecided.update(fit)
    elif z: live.append((t,m,fit))
print("exact base projection histogram",dict(stats),"live templates",
      Counter(m for t,m,fit in live),"position union",
      len(set().union(*(fit for t,m,fit in live))),flush=True)

class Placements:
    def __init__(self,t,kA,kB):
        self.t=t; self.s=s=Minisat22(); p=IDPool()
        self.lits={}
        self.kA=kA; self.kB=kB
        a,b=t.index('a'),t.index('b')
        runs=[[],[],[]]
        for typ,k in (('A',kA),('B',kB)):
            group=[]
            for j in range(len(t)+1):
                allowed=test(insert(t,[j],typ))
                if allowed is False: continue
                xs=[p.id() for _ in range(k)]
                self.lits[typ,j]=xs
                for x,y in zip(xs,xs[1:]): s.add_clause([-y,x])
                group.extend(xs); runs[0 if j<=a else 1 if j<=b else 2].extend(xs)
            if len(group)<k: s.add_clause([])
            else:
                s.append_formula(CardEnc.equals(group,bound=k,vpool=p,
                                                encoding=EncType.seqcounter).clauses)
        self.at=[]
        for xs in runs[:2]:
            if xs:
                with ITotalizer(lits=xs,ubound=min(kA+kB,len(xs)),top_id=p.top) as it:
                    s.append_formula(it.cnf.clauses)
                    p.top=it.top_id
                    self.at.append(list(it.rhs))
            else: self.at.append([])
        # ITotalizer supports upper bounds via negative outputs, not
        # lower bounds via positive outputs. Upper-bound ALL three runs;
        # exactness then follows from their fixed total kA+kB.
        xs=runs[2]
        if xs:
            with ITotalizer(lits=xs,ubound=min(kA+kB,len(xs)),top_id=p.top) as it:
                s.append_formula(it.cnf.clauses)
                self.at.append(list(it.rhs))
        else: self.at.append([])

    def trypos(self,u,v):
        t=self.t; a,b=t.index('a'),t.index('b')
        caps=[u-a,(v-u)-(b-a),(39-v)-(len(t)-1-b)]
        assert min(caps)>=0 and sum(caps)==self.kA+self.kB
        ass=[-rhs[k] for rhs,k in zip(self.at,caps) if k<len(rhs)]
        for trial in range(450):
            if monotonic()>deadline: return None
            self.s.conf_budget(3000)
            z=self.s.solve_limited(assumptions=ass)
            if z is not True: return z
            model=set(self.s.get_model())
            gs={typ:[] for typ in 'AB'}
            for (typ,j),xs in self.lits.items():
                gs[typ].extend([j]*sum(x in model for x in xs))
            cut=False
            for typ,q in gs.items():
                if test(insert(t,q,typ),1400) is not False: continue
                # A nonextendible submultiset remains nonextendible in
                # any placement containing it; learn only definite UNSAT.
                for i in reversed(range(len(q))):
                    sub=q[:i]+q[i+1:]
                    if test(insert(t,sub,typ),600) is False: q=sub
                assert q
                self.s.add_clause([-self.lits[typ,j][k-1] for j,k in Counter(q).items()])
                stats["placement cuts"]+=1
                cut=True
                break
            if cut: continue
            # One absolute interleaving, not an exhaustive interleaving
            # test. Its failure CANNOT exclude the placement or position.
            cntA,cntB=Counter(gs['A']),Counter(gs['B'])
            full=''.join('A'*cntA[j]+'B'*cntB[j]+c for j,c in enumerate(t+' '))[:-1]
            assert len(full)==40 and (full.index('a'),full.index('b'))==(u,v)
            test(full,300)
            return True
        return None

for ix,(t,m,fit) in enumerate(sorted(live,key=lambda z:(len(z[2]),z[0]))):
    for kA,kB in ([(8,8)] if m==6 else [(7,8),(8,7)]):
        relevant=fit-possible
        if not relevant: continue
        if monotonic()>deadline:
            undecided.update(relevant); continue
        obj=Placements(t,kA,kB)
        for uv in sorted(relevant):
            z=obj.trypos(*uv) if monotonic()<deadline else None
            if z: possible.add(uv)
            elif z is None: undecided.add(uv)
        obj.s.delete()
    if ix%5==0:
        print("template",ix+1,"/",len(live),"paired projections not excluded",
              len(possible),"elapsed",round(monotonic()-start,1),flush=True)
ruled=positions-possible-undecided
print("(7,9) total",len(positions),"exactly excluded including prior gap test",
      len(ruled),"not excluded by grouped projection",len(possible),
      "undecided only",len(undecided-possible),"query counts",dict(stats),
      "remaining positions",sorted(positions-ruled),flush=True)
for o in graphs.values(): o.s.delete()
```
