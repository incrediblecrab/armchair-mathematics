```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 254
seeds = [
    "HHHHHHHGHHaGGGGZGZKGGZKKZKKZKZZb",
    "GHHHHHaGGGGGKKZGZZZKZZZKZKKbHHHH",
]
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P,tuple(9-i for i in P))

# Lift BOTH previously feasible (6,9) marginals to 40. Only the order
# of the retained vertices is fixed: even their mutual edges are free.
# B denotes the other good class, all red to b. Later also delete some
# or all of G; a partial test then allows precisely the missing numbers
# of each type in the anchor degree bounds.
def certificate(B):
    n=len(B)
    @lru_cache(None)
    def f(i,j,atlow,k):
        if not k: return 1
        if j-i<=k: return 0
        if atlow:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[j,h])
    U=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in combinations(range(n),2) if not B[i,j])
                 for side in (False,True))+(int(((U@U@U@U)*U).sum()),)

class Fixed:
    def __init__(self,n):
        s=self.s=Cadical195()
        ee=list(combinations(range(n),2))
        e=self.e={xy:i for i,xy in enumerate(ee,1)}
        self.p=p=IDPool(start_from=len(ee)+1)
        W={(x,y):p.id() for x,y in ee if y-x>=2}
        for x,y,z in combinations(range(n),3):
            s.add_clause([-e[x,y],-e[y,z],W[x,z]])
            if y-x>=2 and z-y>=2: s.add_clause([-W[x,y],-W[y,z],-e[x,z]])
        L,R={},{}
        for width in range(1,n):
            for x in range(n-width):
                y=x+width
                for d,o,lo in ((L,R,True),(R,L,False)):
                    old=(x,y-1) if lo else (x+1,y)
                    flip=(x+1,y) if lo else (x,y-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [p.id()]
                        if rhs: d[x,y,k]=rhs[0]
                        if (*old,k) in d: s.add_clause([-d[*old,k],*rhs])
                        if k==2: s.add_clause([e[x,y],*rhs])
                        elif (*flip,k-1) in o: s.add_clause([e[x,y],-o[*flip,k-1],*rhs])
        # Exact prefix thresholds for blue degrees shared by every word.
        # Upper and lower assumptions are both valid for this encoding.
        self.degree={}
        def thresholds(xs):
            prev={}
            for i,z in enumerate(xs,1):
                cur={}
                for k in range(1,min(28,i)+1):
                    v=cur[k]=p.id(); a=prev.get(k); b=prev.get(k-1)
                    if a: s.add_clause([-a,v])
                    s.add_clause(([-b] if k>1 else [])+[-z,v])
                    s.add_clause([-v,z]+([a] if a else []))
                    if k>1: s.add_clause([-v,b]+([a] if a else []))
                prev=cur
            return prev
        for x in range(n):
            self.degree[x]=thresholds([e[min(x,y),max(x,y)] for y in range(n) if y!=x])
            if 28 in self.degree[x]: s.add_clause([-self.degree[x][28]])

graphs={}
stats=Counter()
cache={}
def test(t,gmax,bmax,budget):
    n=len(t)
    key=(t,gmax,bmax)
    if key in cache: return cache[key]
    if n not in graphs: graphs[n]=Fixed(n)
    o=graphs[n]; s=o.s
    g=o.p.id()
    def cl(xs): s.add_clause([-g,*xs])
    def e(x,y): return o.e[min(x,y),max(x,y)]
    by={h:[i for i,c in enumerate(t) if c==h] for h in 'KHZGB'}
    a,b=t.index('a'),t.index('b')
    assert len(by['K'])==6 and len(by['H'])==9
    assert len(by['Z'])+gmax+bmax==23
    ass=[g,e(a,b),o.degree[a][25-bmax+len(by['B'])],
         o.degree[b][25-gmax+len(by['G'])]]
    for x in by['K']+by['H']: ass.extend([e(a,x),e(b,x)])
    for C in (by['K'],by['H'],[a]+by['G'],[b]+by['B']):
        ass.extend(-e(x,y) for x,y in combinations(C,2))
        if len(C)==9:
            for z in range(n):
                if z not in C:
                    v=sorted(C+[z])
                    for pat in paths:
                        seq=[v[i] for i in pat]
                        cl([e(x,y) for x,y in zip(seq,seq[1:]) if z in (x,y)])
    for x in by['Z']:
        ass.extend(-e(x,y) for y in by['K'])
        cl([-e(a,x),-e(b,x)])
    for h in 'GB':
        for x in by[h]:
            inside=a<x<b
            own=by['K' if inside else 'H']; other=by['H' if inside else 'K']
            w=a if inside else b
            rank=lambda y:(y-w)%n
            later=(h=='G')==inside
            ok=[z for z in own if (rank(z)>rank(x))==later]
            ass.extend(-e(x,z) for z in own if z not in ok)
            cl([e(x,z) for z in ok]); cl([e(x,z) for z in other])
    s.conf_budget(budget)
    ans=s.solve_limited(assumptions=ass)
    if ans and n==40:
        model=set(s.get_model())
        B=np.zeros((n,n),bool)
        for (x,y),z in o.e.items(): B[x,y]=B[y,x]=z in model
        cnt=certificate(B)
        assert cnt==(0,0,0)
        print("WITNESS (6,9) anchor positions",a,b,"word",t,
              "symmetric blue row masks, bit j = edge to j:",
              [sum(1<<j for j in range(n) if B[i,j]) for i in range(n)],
              "certificate",cnt,flush=True)
        raise SystemExit
    s.add_clause([-g])
    if ans is not None: cache[key]=ans
    stats[str(ans)]+=1
    return ans

def put(t,q):
    c=Counter(q)
    return ''.join('B'*c[i]+x for i,x in enumerate(t+' '))[:-1]

# Ask whether *some* placement of all B passes. A definite UNSAT
# submultiset forbids every supermultiset, regardless of inserted G's.
# If a small fixed-order SAT call times out, only an independent UNSAT
# subset may block that placement; never learn from the timeout.
def lift(t,gmax,bmax,stop):
    from pysat.solvers import Minisat22
    with Minisat22() as s:
        p=IDPool(); ls={}
        for i in range(len(t)+1):
            if monotonic()>stop: return None
            if test(put(t,[i]),gmax,bmax,550) is False: continue
            ls[i]=[p.id() for _ in range(bmax)]
            for a,b in zip(ls[i],ls[i][1:]): s.add_clause([-b,a])
        vs=[z for row in ls.values() for z in row]
        if len(vs)<bmax: return False
        s.append_formula(CardEnc.equals(vs,bound=bmax,vpool=p,encoding=EncType.seqcounter).clauses)
        while monotonic()<stop:
            s.conf_budget(3000); r=s.solve_limited()
            if r is not True: return r
            model=set(s.get_model())
            q=[i for i,row in ls.items() for z in row if z in model]
            assert len(q)==bmax
            # Find a blocking deletion using exponentially increasing
            # prefix sizes before invoking the full order-40 query.
            bad=None
            for k in sorted({min(bmax,v) for v in (2,4,6,bmax)}):
                sub=q[:k]
                r=test(put(t,sub),gmax,bmax,1100 if k<bmax else 3000)
                if r is False:
                    bad=sub
                    break
            if bad is None: return r
            for i in reversed(range(len(bad))):
                sub=bad[:i]+bad[i+1:]
                if test(put(t,sub),gmax,bmax,650) is False: bad=sub
            if not bad: return False
            s.add_clause([-ls[i][k-1] for i,k in Counter(bad).items()])
            stats["UNSAT placement cuts"]+=1
        return None

for seed in seeds:
    gmax=seed.count('G'); bmax=23-seed.count('Z')-gmax
    assert bmax==8 and len(seed)+bmax==40
    r=test(seed,gmax,bmax,12000)
    print("order",len(seed),"original marginal checked:",r,"word",seed,flush=True)
    assert r is not False
    z=lift(seed,gmax,bmax,min(deadline,monotonic()+44))
    print("all order-40 lifts for this marginal TYPE WORD:",z,
          "elapsed",round(monotonic()-start,1),flush=True)
    if z is not False: continue
    # Generalize this UNSAT certificate by dropping G vertices and
    # still requiring all eight B. Report the exact retained subword.
    reduced=seed
    q=seed.replace('G','')
    w=lift(q,gmax,bmax,min(deadline,monotonic()+15))
    if w is False: reduced=q
    else:
        for i in reversed(range(len(seed))):
            if monotonic()>deadline-2: break
            if i>=len(reduced) or reduced[i]!='G': continue
            q=reduced[:i]+reduced[i+1:]
            w=lift(q,gmax,bmax,min(deadline,monotonic()+7))
            if w is False: reduced=q
    print("certified nonextendible subword, with all B required:",
          reduced,"retained G",reduced.count('G'),"of",gmax,flush=True)

# Exact running union, not the sum of overlapping search counts.
# Track branch exclusions separately from the c>=12 anchor-selection lemma.
univ=set(); eliminated=set()
for u,v in combinations(range(40),2):
    if u+v>39: continue
    A=list(range(u+1,v)); D=list(range(v+1,40))+list(range(u))
    def ex(arc):
        ar=sorted(arc)
        return any(39-j+(u<=j)+(v<=j)<=27 and i+(u>=i)+(v>=i)<=27
                   for k,i in enumerate(ar) for j in ar[k+8:])
    ea,ed=ex(A),ex(D)
    for p in range(min(18,len(A))+1):
        for q in range(min(18,len(D))+1):
            if not(10<=p+q<=18 and (not p*q or max(p,q)<=9)): continue
            key=u,v,p,q; univ.add(key)
            if ((not ea and ((p==9 and q) or p>=17)) or
                (not ed and ((q==9 and p) or q>=17)) or
                (p*q and p+q>=16)):
                eliminated.add(key)
            if p==18 or q==18:
                inn=p==18; h=(len(A) if inn else len(D))-18
                if (h==0 or h==1 and (not inn or u<=7) or
                    h==2 and (inn and u<=5 or not inn and u>=6) or
                    h==3 and (inn and 1<=u<=3 or not inn and u>=7)):
                    eliminated.add(key)
            if ((p==9 and q<=7 and q and (u,v)==(4,14)) or
                (p==9 and q<=6 and q and (u,v)==(5,15)) or
                (q==9 and 1<=p<=7 and (u,v) in ((3,33),(4,34))) or
                ((p,q)==(9,6) and (u,v) in ((0,28),(2,33),(2,34),(3,33),
                                               (3,34),(3,35),(3,36),(4,35))) or
                ((p,q)==(6,9) and v==u+7 and u<=5)):
                eliminated.add(key)
# Rebuild the smaller previously reported gap-profile exclusions.
@lru_cache(None)
def gapwords(p,m):
    from pysat.solvers import Minisat22
    if not m: return ((),)
    prev=set(gapwords(p,m-1)); out=[]
    for pre in prev:
        for j in range(pre[-1] if pre else 0,p+1):
            g=pre+(j,)
            if not all(g[:i]+g[i+1:] in prev for i in range(m-1)): continue
            t=''.join('Z'*g.count(i)+('K' if i<p else '') for i in range(p+1))
            Z=[i for i,h in enumerate(t) if h=='Z']
            e={xy:z for z,xy in enumerate(combinations(Z,2),1)}
            clauses=set(); fail=False
            for s in combinations(range(len(t)),10):
                for pat in paths:
                    path=[s[i] for i in pat]
                    cl=tuple(sorted(e[min(x,y),max(x,y)] for x,y in zip(path,path[1:])
                                    if t[x]==t[y]=='Z'))
                    if not cl: fail=True; break
                    clauses.add(cl)
                if fail: break
            if fail: continue
            for s in combinations(Z,5):
                clauses.add(tuple(-e[min(s[i-1],s[i]),max(s[i-1],s[i])] for i in range(5)))
            with Minisat22(bootstrap_with=clauses) as so:
                if so.solve(): out.append(g)
    return tuple(out)
@lru_cache(None)
def prof(p,m,inside):
    out=set()
    for g in gapwords(p,m):
        t=''.join('Z'*g.count(i)+('K' if i<p else '') for i in range(p+1))
        for i in range(len(t)+1):
            for j in range(i,len(t)+1):
                if 'K' not in (t[:i]+t[j:] if inside else t[i:j]):
                    out.add((i,j-i,len(t)-j))
    return out
@lru_cache(None)
def joined(p,q):
    m=22-p-q
    return {(a+d,b+e,c+f) for i in range(m+1) for a,b,c in prof(p,i,True)
            for d,e,f in prof(q,m-i,False)}
for u,v,p,q in univ-eliminated:
    if min(p,q)>=6 and not any(a<=u and b<=v-u-1 and c<=39-v
                               for a,b,c in joined(p,q)):
        eliminated.add((u,v,p,q))
remain={k for k in univ-eliminated if k[2]+k[3]>=12}
print("distinct individually excluded",len(eliminated),"of",len(univ),
      "selected-anchor branches remaining",len(remain),
      "by c and one-/two-arc occupancy",
      sorted(Counter((p+q,1+bool(p*q)) for u,v,p,q in remain).items()),
      "fixed-order queries",dict(stats),flush=True)
for o in graphs.values(): o.s.delete()
```
