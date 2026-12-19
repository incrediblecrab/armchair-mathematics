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
deadline = start + 255
P = (0,9,1,8,2,7,3,6,4,5)
paths = (P,tuple(9-i for i in P))

# (inside,outside)=(6,9). Every noncommon vertex sees the outside
# K9. Call it exceptional iff it misses the inside K6 entirely.
# There are 23 noncommon vertices, at most eight good vertices of
# either anchor type, hence at least seven exceptions. At most FIVE
# noncommon vertices miss both anchors, even in a deletion: each
# anchor needs nine exclusive neighbors and the two lists are disjoint.
# If ALL exceptions are present, stronger separate degree bounds apply.
swap = str.maketrans('abAB','baBA')
def canon(t): return min(t,t[::-1].translate(swap))
positions = {(u,v) for u,v in combinations(range(40),2)
             if u+v<=39 and v-u-1>=6 and 39-v+u>=9}
assert len(positions)==264

@lru_cache(None)
def fit3(left,middle,right):
    return frozenset((u,v) for u,v in positions
                     if (u>=left and v-u-1>=middle and 39-v>=right)
                     or (u>=right and v-u-1>=middle and 39-v>=left))
def fit(t):
    a,b=t.index('a'),t.index('b')
    return fit3(a,b-a-1,len(t)-1-b)

def kw(g):
    return ''.join('Z'*g.count(i)+('K' if i<6 else '') for i in range(7))

def gap_ok(g):
    t=kw(g); Z=[i for i,c in enumerate(t) if c=='Z']
    ee={xy:k for k,xy in enumerate(combinations(Z,2),1)}
    cs=set()
    for q in combinations(range(len(t)),10):
        for pat in paths:
            seq=[q[i] for i in pat]
            cl=tuple(sorted(ee[min(x,y),max(x,y)] for x,y in zip(seq,seq[1:])
                            if t[x]==t[y]=='Z'))
            if not cl: return False
            cs.add(cl)
    for q in combinations(Z,5):
        cs.add(tuple(-ee[min(q[i-1],q[i]),max(q[i-1],q[i])] for i in range(5)))
    with Minisat22(bootstrap_with=cs) as s: return s.solve()

G={()}
for m in range(1,8):
    G={v for t in G for h in range(t[-1] if t else 0,7) for v in [t+(h,)]
       if all(v[:i]+v[i+1:] in G for i in range(m-1)) and gap_ok(v)}
assert len(G)==111

@lru_cache(None)
def mix(nh,nz):
    return tuple(''.join('H' if i in idx else 'Z' for i in range(nh+nz))
                 for q in combinations(range(nh+nz),nh) for idx in [set(q)])

def seeds():
    out=set()
    for g in G:
        s=kw(g)
        for i in range(s.index('K')+1):
            for j in range(s.rindex('K')+1,len(s)+1):
                for h in range(10):
                    for left in mix(h,i):
                        for right in mix(9-h,len(s)-j):
                            t=canon(left+'a'+s[i:j]+'b'+right)
                            if fit(t): out.add(t)
    return out

class FixedOrder:
    def __init__(self,n):
        self.s=s=Cadical195(); self.n=n
        self.ee=ee=list(combinations(range(n),2))
        self.e=e={xy:i for i,xy in enumerate(ee,1)}
        self.p=p=IDPool(start_from=len(ee)+1)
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

def certificate(B):
    n=len(B)
    @lru_cache(None)
    def f(i,j,atlow,k):
        if not k: return 1
        if j-i<=k: return 0
        if atlow: return sum(f(i,h,False,k-1) for h in range(i+1,j) if not B[i,h])
        return sum(f(h,j,True,k-1) for h in range(i+1,j) if not B[h,j])
    A=np.triu(B.astype(np.int64),1)
    return tuple(sum(f(i,j,side,8) for i,j in combinations(range(n),2) if not B[i,j])
                 for side in (False,True))+(int(((A@A@A@A)*A).sum()),)

graphs={}; memo={}; hist=Counter()
def test(t,totals=None,budget=950):
    mirror=t[::-1].translate(swap)
    if mirror<t:
        t=mirror
        if totals is not None: totals=totals[::-1]
    key=t,totals
    if key in memo: return memo[key]
    n=len(t)
    if n not in graphs: graphs[n]=FixedOrder(n)
    o=graphs[n]; s=o.s
    a,b=t.index('a'),t.index('b')
    by={h:[i for i,c in enumerate(t) if c==h] for h in 'KHZAB'}
    K,H,Z=by['K'],by['H'],by['Z']
    def e(i,j): return o.e[min(i,j),max(i,j)]
    gate=o.p.id()
    def cl(xs): s.add_clause([-gate,*xs])
    def bound(xs,lo,hi):
        if len(xs)<lo or hi<0: cl([]); return
        if lo>0:
            for c in CardEnc.atleast(xs,bound=lo,vpool=o.p,encoding=EncType.seqcounter).clauses:
                cl(c)
        if hi<len(xs):
            for c in CardEnc.atmost(xs,bound=hi,vpool=o.p,encoding=EncType.seqcounter).clauses:
                cl(c)
    units=[gate,e(a,b)]
    for x in K+H: units.extend([e(a,x),e(b,x)])
    for C in (K,H,[a]+by['A'],[b]+by['B']):
        units.extend(-e(x,y) for x,y in combinations(C,2))
        if len(C)==9:
            for x in range(n):
                if x in C: continue
                q=sorted(C+[x])
                for pat in paths:
                    seq=[q[h] for h in pat]
                    cl([e(h,j) for h,j in zip(seq,seq[1:]) if x in (h,j)])
    for x in Z:
        units.extend(-e(x,h) for h in K)
        cl([-e(a,x),-e(b,x)])
    nongood=Z+by['A']+by['B']
    # Count the (disjoint) anchor incidences within the projection.
    bound([e(w,x) for w in (a,b) for x in nongood],len(nongood)-5,len(nongood))
    for typ in 'AB':
        for x in by[typ]:
            inside=a<x<b; own=K if inside else H; other=H if inside else K
            pivot=a if inside else b
            rank=lambda i:(i-pivot)%n
            later=(typ=='A')==inside
            ok=[h for h in own if (rank(h)>rank(x))==later]
            cl([e(x,h) for h in ok]); cl([e(x,h) for h in other])
            units.extend(-e(x,h) for h in own if h not in ok)
    if totals is not None:
        kA,kB=totals
        assert len(Z)+kA+kB==23
        # A is red to a, B is red to b. Missing good vertices of the
        # wrong type cannot contribute to the projected anchor degree.
        for w,missing in ((a,kB-len(by['B'])),(b,kA-len(by['A']))):
            bound([e(w,x) for x in nongood],9-missing,11)
    if n==40:
        for x in range(n):
            bound([e(x,y) for y in range(n) if x!=y],25 if x in (a,b) else 0,27)
    s.conf_budget(budget)
    ans=s.solve_limited(assumptions=units)
    if n==40 and ans:
        model=set(s.get_model())
        B=np.zeros((n,n),bool)
        for (i,j),v in o.e.items(): B[i,j]=B[j,i]=v in model
        cnt=certificate(B)
        assert cnt==(0,0,0)
        print("WITNESS (6,9)",a,b,"full symmetric blue masks",
              [sum(1<<j for j in range(n) if B[i,j]) for i in range(n)],
              "certificate",cnt,flush=True)
        raise SystemExit
    s.add_clause([-gate])
    if ans is not None: memo[key]=ans
    hist[str(ans)]+=1
    return ans

front=seeds(); complete=[]; unknown_cover=set()
for m in range(7,24):
    if not front: break
    live=set(); true_full=Counter(); count=Counter()
    for t in sorted(front):
        if monotonic()>deadline-15:
            unknown_cover.update(fit(t)); continue
        ans=test(t,None)
        count[str(ans)]+=1
        if ans is False: continue
        # A timeout keeps this partial template alive for extensions.
        live.add(t)
        for kA in range(max(0,23-m-8),min(8,23-m)+1):
            kB=23-m-kA
            ans=test(t,(kA,kB))
            true_full[str(ans)]+=1
            if ans is not False: complete.append((t,kA,kB))
    print("exceptions",m,"partial canonical orders",len(front),
          "partial tests",dict(count),"exact-total projection tests",dict(true_full),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()>deadline-15:
        for t in live: unknown_cover.update(fit(t))
        break
    if m==23: break
    nxt=set()
    for t in live:
        for j in range(len(t)+1):
            if j and t[j-1]=='Z': continue
            q=canon(t[:j]+'Z'+t[j:])
            if q in nxt or not fit(q): continue
            if all(canon(q[:i]+q[i+1:]) in live for i,c in enumerate(q)
                   if c=='Z' and (not i or q[i-1]!='Z')):
                nxt.add(q)
    front=nxt
print("complete-exception layouts and possible good-class splits",
      Counter((t.count('Z'),x,y) for t,x,y in complete),
      "anchor representatives covered",
      len(set().union(*(fit(t) for t,x,y in complete))),flush=True)

def insert(t,q,h):
    cnt=Counter(q)
    return ''.join(h*cnt[i]+c for i,c in enumerate(t+' '))[:-1]

# Try to place each entire good clique independently. A deletion keeps
# every vertex of K,H,Z, so a failed gap multiset is a permanent cut.
def marginal(t,typ,k,kA,kB,stop):
    if not k: return True
    p=IDPool(); lits={}
    with Minisat22() as s:
        for j in range(len(t)+1):
            if monotonic()>stop: return None
            if test(insert(t,[j],typ),(kA,kB),400) is False: continue
            xs=lits[j]=[p.id() for _ in range(k)]
            for a,b in zip(xs,xs[1:]): s.add_clause([-b,a])
        group=[x for xs in lits.values() for x in xs]
        if len(group)<k: return False
        s.append_formula(CardEnc.equals(group,bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
        for trial in range(700):
            if monotonic()>stop: return None
            s.conf_budget(1800); z=s.solve_limited()
            if z is not True: return z
            model=set(s.get_model()); q=[j for j,xs in lits.items() for x in xs if x in model]
            z=test(insert(t,q,typ),(kA,kB),800)
            if z is not False: return z
            for i in reversed(range(len(q))):
                sub=q[:i]+q[i+1:]
                if test(insert(t,sub,typ),(kA,kB),450) is False: q=sub
            if not q: return False
            s.add_clause([-lits[j][c-1] for j,c in Counter(q).items()])
            hist['gap cuts']+=1
    return None

possible=set(); extra=Counter()
for t,kA,kB in sorted(complete,key=lambda z:(len(fit(z[0])),-z[0].count('Z'),z)):
    f=fit(t)-possible
    if not f: continue
    if monotonic()>deadline-1:
        unknown_cover.update(f); continue
    r=[]
    for typ,k in sorted((('A',kA),('B',kB)),key=lambda z:-z[1]):
        z=marginal(t,typ,k,kA,kB,min(deadline,monotonic()+1.3))
        r.append(z)
        if z is False: break
    if False in r: extra['excluded split']+=1
    elif all(z is True for z in r):
        extra['separate projections SAT']+=1; possible.update(f)
    else:
        extra['undecided split']+=1; unknown_cover.update(f)
left=possible|unknown_cover
print("(6,9) EXACT exclusions",len(positions-left),"of 264; separate projections feasible",
      len(possible),"undecided only",len(unknown_cover-possible),"extension census",dict(extra),
      "query histogram",dict(hist),"elapsed",round(monotonic()-start,1),flush=True)
if len(left)<=50: print("remaining anchor positions",sorted(left),flush=True)
for o in graphs.values(): o.s.delete()
```
