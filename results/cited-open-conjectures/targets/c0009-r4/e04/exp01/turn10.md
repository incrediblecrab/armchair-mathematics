```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195, Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = monotonic()
deadline = start + 259
pat = (0,9,1,8,2,7,3,6,4,5)
paths = (pat, tuple(9-i for i in pat))

# Both common cliques have order 8. The 22 noncommon vertices split
# into good vertices (seeing both cliques) and exceptions. The good
# vertices form two red cliques A+a, B+b as in turn 7, so at most 16
# are good. Assign each exception to ONE common clique it misses.
# Exceptions assigned to the same K8 form a blue clique (else K10),
# so at most four get either assignment. The total is 6, 7, or 8.
def gap_ok(g):
    s = ''.join('X'*g.count(i)+('K' if i<8 else '') for i in range(9))
    for t in combinations(range(len(s)),10):
        for p in paths:
            if all(not(s[t[i]]==s[t[j]]=='X') for i,j in zip(p,p[1:])):
                return False
    return True

gapwords = {0:[()]}
for m in range(1,5):
    gapwords[m] = [w+(g,) for w in gapwords[m-1]
                   for g in range(w[-1] if w else 0,9) if gap_ok(w+(g,))]
assert [len(gapwords[m]) for m in range(5)] == [1,9,5,1,1]

@lru_cache(None)
def weave(x,y):
    if not x or not y: return (x+y,)
    return (tuple(x[0]+s for s in weave(x[1:],y)) +
            tuple(y[0]+s for s in weave(x,y[1:])))

def splitwords(k,inner):
    K,X = ('K','X') if inner else ('H','Y')
    for g in gapwords[k]:
        s = ''.join(X*g.count(i)+(K if i<8 else '') for i in range(9))
        for i in range(len(s)+1):
            for j in range(i,len(s)+1):
                if K not in (s[:i]+s[j:] if inner else s[i:j]):
                    yield s[:i],s[i:j],s[j:]

def templates(k,h):
    for l,m,r in splitwords(k,True):
        for L,M,R in splitwords(h,False):
            for x in weave(l,L):
                for y in weave(m,M):
                    for z in weave(r,R):
                        yield x+'a'+y+'b'+z

refl = str.maketrans('abAB','baBA')
def canonical(t):
    return min(t,t[::-1].translate(refl))

@lru_cache(None)
def certificate_paths(seq):
    # For a K9 on seq[:-1] and one extra vertex, an actual P10 in
    # either orientation reduces to one or two incident edges.
    K,x = seq[:-1],seq[-1]
    vs=sorted(seq)
    ans=[]
    for p in paths:
        t=[vs[i] for i in p]
        ans.append(tuple(tuple(sorted((i,j))) for i,j in zip(t,t[1:]) if x in (i,j)))
    return tuple(ans)

class Graph:
    def __init__(self,n):
        self.n=n; self.s=s=Cadical195()
        ee=list(combinations(range(n),2))
        self.e=e={xy:k for k,xy in enumerate(ee,1)}
        self.pool=p=IDPool(start_from=len(ee)+1)
        W={(i,j):p.id() for i,j in ee if j-i>=2}
        for i,k,j in combinations(range(n),3):
            s.add_clause([-e[i,k],-e[k,j],W[i,j]])
            if k-i>=2 and j-k>=2: s.add_clause([-W[i,k],-W[k,j],-e[i,j]])
        L,R={},{}
        for width in range(1,n):
            for i in range(n-width):
                j=i+width
                for d,o,lo in ((L,R,True),(R,L,False)):
                    old=(i,j-1) if lo else (i+1,j)
                    flip=(i+1,j) if lo else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [p.id()]
                        if rhs: d[i,j,k]=rhs[0]
                        if (*old,k) in d: s.add_clause([-d[*old,k],*rhs])
                        if k==2: s.add_clause([e[i,j],*rhs])
                        elif (*flip,k-1) in o: s.add_clause([e[i,j],-o[*flip,k-1],*rhs])

graphs={}
answers={}
stats=Counter()

def certificate(B):
    n=len(B)
    @lru_cache(None)
    def f(i,j,atlow,k):
        if not k: return 1
        if j-i<=k: return 0
        if atlow:
            return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in combinations(range(n),2) if not B[i,j])
                 for side in (False,True))+(int(((A@A@A@A)*A).sum()),)

def test(t,budget=700):
    t=canonical(t)
    if t in answers: return answers[t]
    n=len(t)
    if n not in graphs: graphs[n]=Graph(n)
    o=graphs[n]; s=o.s
    a,b=t.index('a'),t.index('b')
    by={h:[i for i,c in enumerate(t) if c==h] for h in 'KHXYAB'}
    def e(i,j): return o.e[min(i,j),max(i,j)]
    g=o.pool.id()
    def clause(c): s.add_clause([-g,*c])
    units=[g,e(a,b)]
    for h in 'KH':
        for x in by[h]: units.extend((e(a,x),e(b,x)))
    for C in (by['K'],by['H'],[a]+by['A'],[b]+by['B']):
        units.extend(-e(x,y) for x,y in combinations(C,2))
        if len(C)==9:
            for z in range(n):
                if z not in C:
                    for eds in certificate_paths(tuple(C+[z])):
                        clause([o.e[xy] for xy in eds])
    for h,z in (('K','X'),('H','Y')):
        for x in by[z]:
            clause([-e(a,x),-e(b,x)])
            units.extend(-e(x,y) for y in by[h])
        units.extend(e(x,y) for x,y in combinations(by[z],2))
        if len(by[z])==4:
            for x in range(n):
                if x not in by[h]+by[z]+[a,b]:
                    clause([e(x,y) for y in by[h]])
    for typ in 'AB':
        for x in by[typ]:
            inside=a<x<b
            own=by['K' if inside else 'H']
            other=by['H' if inside else 'K']
            rank=lambda y:(y-(a if inside else b))%n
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
        model=set(s.get_model()); B=np.zeros((n,n),bool)
        for (i,j),v in o.e.items(): B[i,j]=B[j,i]=v in model
        cnt=certificate(B)
        assert cnt==(0,0,0)
        print("WITNESS (8,8), anchors",a,b,"symmetric blue masks",
              [sum(1<<j for j in range(n) if B[i,j]) for i in range(n)],
              "certificate",cnt,flush=True)
        raise SystemExit
    s.add_clause([-g])
    if ans is not None: answers[t]=ans
    stats["graph "+str(ans)]+=1
    return ans

positions={(u,v) for u,v in combinations(range(40),2)
           if u+v<=39 and min(v-u-1,39-v+u)>=8}
@lru_cache(None)
def fits(a,b,n):
    return frozenset((u,v) for u,v in positions
                     if a<=u and b-a<=v-u and n-1-b<=39-v)
live=[]
undecided=set()
for total in (6,7,8):
    for k in range(total-4,5):
        h=total-k; hist=Counter()
        for t in templates(k,h):
            fit=fits(t.index('a'),t.index('b'),len(t))
            if not fit: continue
            if total>6 and any(answers.get(canonical(t[:i]+t[i+1:])) is False
                               for i,x in enumerate(t) if x in 'XY'):
                hist["deletion UNSAT"]+=1; continue
            if monotonic()>deadline-10:
                undecided.update(fit); hist["untested"]+=1; continue
            z=test(t,1300)
            hist[str(z)]+=1
            if z is True: live.append((t,fit))
            if z is None: undecided.update(fit)
        print("assigned exceptions (X,Y)",(k,h),"base census",dict(hist),
              "elapsed",round(monotonic()-start,1),flush=True)

print("base feasible orders",len(live),"positions covered",
      len(set().union(*(s for _,s in live))),"undecided positions",len(undecided),
      flush=True)

def insert(t,q,typ):
    c=Counter(q)
    return ''.join(typ*c[i]+x for i,x in enumerate(t+' '))[:-1]

# Solve a gap-multiplicity relaxation for one of the good red cliques.
# A learned multiset forbiddance is valid in every anchor placement of
# this particular base: deleting vertices preserves all tested demands.
memo_single={}
def single(t,typ,k,stop):
    key=(t,typ,k)
    if key in memo_single: return memo_single[key]
    p=IDPool()
    with Minisat22() as s:
        lits={}; group=[]
        for j in range(len(t)+1):
            if monotonic()>stop: return None
            if test(insert(t,[j],typ)) is False: continue
            xs=lits[j]=[p.id() for _ in range(k)]
            for x,y in zip(xs,xs[1:]): s.add_clause([-y,x])
            group.extend(xs)
        if len(group)<k:
            memo_single[key]=False; return False
        s.append_formula(CardEnc.equals(group,bound=k,vpool=p,
                                        encoding=EncType.seqcounter).clauses)
        for _ in range(450):
            if monotonic()>stop: return None
            s.conf_budget(1800); z=s.solve_limited()
            if z is False:
                memo_single[key]=False; return False
            if z is None: return None
            model=set(s.get_model())
            q=[j for j,xs in lits.items() for x in xs if x in model]
            z=test(insert(t,q,typ),750)
            if z is not False:
                if z: memo_single[key]=True
                return z
            for i in reversed(range(len(q))):
                sub=q[:i]+q[i+1:]
                if test(insert(t,sub,typ),450) is False: q=sub
            assert q
            s.add_clause([-lits[j][c-1] for j,c in Counter(q).items()])
            stats["gap cuts"]+=1
    return None

# Group reflected base words before doing identical extension queries.
families=defaultdict(set)
for t,fit in live: families[canonical(t)].update(fit)
possible=set()
extended=Counter()
for t,fit in sorted(families.items(),key=lambda z:(len(z[1]),z[0])):
    m=t.count('X')+t.count('Y')
    g=22-m
    outcomes=[]
    for k in range(g-8,9):
        if monotonic()>deadline-2:
            outcomes.append(None); continue
        stop=min(deadline,monotonic()+1.8)
        x=single(t,'A',k,stop)
        if x is False:
            outcomes.append(False); continue
        y=single(t,'B',g-k,stop)
        outcomes.append(False if y is False else True if x and y else None)
    if all(z is False for z in outcomes): extended["excluded"]+=1
    elif any(z is True for z in outcomes):
        extended["marginal SAT"]+=1; possible.update(fit)
    else:
        extended["undecided"]+=1; undecided.update(fit)
ruled=positions-possible-undecided
print("(8,8) overall exclusions",len(ruled),"of",len(positions),
      "base reflection families",len(families),"extension census",dict(extended),
      "positions compatible with both separate good cliques",len(possible),
      "undecided only",len(undecided-possible),"queries",dict(stats),
      "elapsed",round(monotonic()-start,1),flush=True)
if len(ruled)<=50: print("excluded positions",sorted(ruled),flush=True)
elif len(positions-ruled)<=50: print("remaining positions",sorted(positions-ruled),flush=True)
for o in graphs.values(): o.s.delete()
```
