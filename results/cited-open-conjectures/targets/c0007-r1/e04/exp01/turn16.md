```python
from itertools import combinations as C, permutations, chain
from collections import Counter
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin=monotonic()

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.F=[]
        self.n=0
    def var(self):
        self.n+=1
        return self.n
    def add(self,*xs):
        if not any(x is True for x in xs):
            self.F.append([x for x in xs if x is not False])
    def AND(self,xs):
        xs=list(xs)
        if any(x is False for x in xs):
            return False
        xs=[x for x in xs if x is not True]
        if len(xs)<2:
            return xs[0] if xs else True
        z=self.var()
        self.add(z,*(neg(x) for x in xs))
        for x in xs:
            self.add(-z,x)
        return z
    def OR(self,xs):
        return neg(self.AND(neg(x) for x in xs))
    def cap(self,xs,k):
        xs=list(xs)
        k-=sum(x is True for x in xs)
        xs=[x for x in xs if type(x) is not bool]
        if k<0:
            self.add()
        elif k<len(xs):
            f=CardEnc.atmost(xs,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(f.nv,self.n)
            self.F.extend(f.clauses)

def limited(s,sec,units=()):
    t=Timer(max(.01,sec),s.interrupt)
    t.daemon=True
    t.start()
    try:
        return s.solve_limited(assumptions=list(units),expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def rup(F,proof,sec):
    end=monotonic()+sec
    k=0
    with Solver(name='m22',bootstrap_with=F) as s:
        for line in chain(proof,['0']):
            if line.startswith('d'):
                continue
            if k%128==0 and monotonic()>end:
                return None
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            k+=1
            if not c:
                return k
            s.add_clause(c)

def checked(F,sec,checksec):
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans=limited(s,sec)
        if ans is True:
            return 'sat',{v for v in s.get_model() if v>0}
        if ans is None:
            return '?',None
        k=rup(F,s.get_proof(),checksec)
        return ('excluded',k) if k is not None else ('unchecked',None)

def ap(h,E,V):
    for a,b,c,d,e,f in C(V,6):
        h.add(*(neg(E[ij]) for ij in ((a,f),(b,f),(b,e),(c,e),(c,d))))

def val(v,pos):
    return v if type(v) is bool else (v in pos if v>0 else -v not in pos)

# At p=8, |D|=12, the ordinary suffix Y has five vertices. D is
# red-complete to P=[1,8]. Each y hits every red pair in P, since the
# common red neighbourhood of a red pair has size <=12. Hence any
# red K5 needs either a red triangle in P, a red triangle in D, or a
# red K4 in T=D+Y: there's no other way to distribute its vertices.
#
# EXACT interface for blue AP6. Zero prefix vertices: test T. One:
# test bf,be,ce,cd in T whenever f is ordinary. Three or more:
# all suffix vertices used by the path see P, hence belong to Y; test
# P+Y in its actual order. Two: e,f must be ordinary. Call e active
# if some later f and some a<b in P have af,bf,be blue. Then precisely
# the dirty ordinary columns (blue cd,ce for c<d<e in T) must avoid
# the active set. Thus only FOUR bits link the two ordered SAT problems.
#
# Precompute actual P+Y masks, keeping only inclusion-minimal active
# sets for each ordered Y graph. Exhaustion is separately RUP checked.
P=tuple(range(8))
Y=tuple(range(8,13))
ij5=tuple(C(range(5),2))
def orders(code):
    g=nx.from_graph6_bytes(code.encode())
    return sorted({sum(1<<j for j,(a,b) in enumerate(ij5) if g.has_edge(o[a],o[b]))
                   for o in permutations(range(5))})

def prefix(mask):
    h=CNF()
    E={ab:h.var() for ab in C(P+Y,2) if ab[0] in P}
    for j,(a,b) in enumerate(ij5):
        E[Y[a],Y[b]]=bool(mask>>j&1)
    for T in C(P,3):
        h.add(*(E[ab] for ab in C(T,2)))
    for a,b in C(P,2):
        for y in Y:
            h.add(E[a,b],E[a,y],E[b,y])
    for a in P:
        h.cap([neg(z) for ab,z in E.items() if a in ab],6)
    ap(h,E,P+Y)
    active=[]
    for i,e in enumerate(Y[:-1]):
        active.append(h.OR(h.AND((E[a,f],E[b,f],E[b,e]))
                           for f in Y[i+1:] for a,b in C(P,2)))
    return h,E,active

codes=('DwC','Des','D`{')
front={}
exhausted=set()
steps=0
for code in codes:
    stats=Counter()
    for mask in orders(code):
        h,E,active=prefix(mask)
        blocks=[]
        samples={}
        with Solver(name='g4',bootstrap_with=h.F) as s:
            while monotonic()-begin<115:
                ans=limited(s,.7)
                if ans is not True:
                    break
                pos={v for v in s.get_model() if v>0}
                w=sum(1<<i for i,v in enumerate(active) if val(v,pos))
                bits={ab for ab,z in E.items() if val(z,pos)}
                actual=sum(1<<i for i,e in enumerate(Y[:-1])
                           if any((a,f) in bits and (b,f) in bits and (b,e) in bits
                                  for a,b in C(P,2) for f in Y[i+1:]))
                assert actual==w
                samples[w]=bits
                c=[neg(v) for i,v in enumerate(active) if w>>i&1]
                s.add_clause(c)
                blocks.append(c)
            else:
                ans=None
        if ans is False:
            status,k=checked(h.F+blocks,1,2)
            if status=='excluded':
                exhausted.add(mask)
                steps+=k
        front[mask]={w:samples[w] for w in samples
                     if not any(v!=w and v&w==v for v in samples)}
        stats['certified frontiers' if mask in exhausted else 'incomplete']+=1
        stats['frontier points']+=len(front[mask])
    print("prefix interface",code,"ordered graphs",len(orders(code)),dict(stats),
          "active masks",dict(Counter(w for m in orders(code) for w in front[m])),
          "cumulative RUP additions",steps,flush=True)

# Work on physical suffix positions 0..16, not on permutations of D.
# at[i,j] means j is the ith ordinary column. The twelve remaining
# positions are D. There is NO symmetry breaking on physical positions.
# Dirty flags and the ordinary graph are observable without constructing
# the prefix. Include only checked prefix obstructions, and use any
# compatible stored prefix for a direct full 25-vertex check.
T=tuple(range(17))
def suffix(code):
    h=CNF()
    E={ab:h.var() for ab in C(T,2)}
    at=[[h.var() for j in T] for i in range(5)]
    for row in at:
        h.add(*row)
        h.cap(row,1)
    for i in range(4):
        for j in T:
            h.add(-at[i][j],*at[i+1][j+1:])
    ordinary=[h.OR(at[i][j] for i in range(5)) for j in T]
    for X in C(T,4):
        h.add(*(E[ab] for ab in C(X,2)))
    for a,b,c in C(T,3):
        h.add(ordinary[a],ordinary[b],ordinary[c],E[a,b],E[a,c],E[b,c])
    ap(h,E,T)
    for b,c,d,e,f in C(T,5):
        h.add(neg(ordinary[f]),-E[b,f],-E[b,e],-E[c,e],-E[c,d])
    for j in T:
        # In z+T red degree <=12, and z is red exactly to D.
        h.cap([neg(ordinary[j])]+[-v for ab,v in E.items() if j in ab],12)
    h.cap(E.values(),57)
    dirty=[h.OR(h.AND((E[c,d],E[c,e])) for c,d in C(T[:e],2)) for e in T]
    dY=[h.OR(h.AND((z,d)) for z,d in zip(row,dirty)) for row in at]
    edgeY=[h.var() for _ in ij5]
    for z,(i,k) in zip(edgeY,ij5):
        for a,b in C(T,2):
            h.add(-at[i][a],-at[k][b],-z,E[a,b])
            h.add(-at[i][a],-at[k][b],z,-E[a,b])
    selectors={}
    for m in orders(code):
        sel=selectors[m]=h.var()
        for j,z in enumerate(edgeY):
            h.add(-sel,z if m>>j&1 else -z)
        if m in exhausted:
            clean=[h.AND(neg(dY[i]) for i in range(4) if w>>i&1) for w in front[m]]
            h.add(-sel,*clean)
    h.add(*selectors.values())
    return h,E,at,selectors

def join(E,at,pos,pre):
    ys=[next(j for j,z in enumerate(row) if val(z,pos)) for row in at]
    ymap={j:8+i for i,j in enumerate(ys)}
    blue=set()
    for a,b in C(range(25),2):
        if b<8:
            hit=(a,b) in pre
        elif a>=8:
            hit=val(E[a-8,b-8],pos)
        else:
            hit=b-8 in ymap and (a,ymap[b-8]) in pre
        if hit:
            blue.add((a,b))
    k=sum(not any(ab in blue for ab in C(X,2)) for X in C(range(25),5))
    a6=sum(all(ab in blue for ab in ((a,f),(b,f),(b,e),(c,e),(c,d)))
           for a,b,c,d,e,f in C(range(25),6))
    assert (k,a6)==(0,0)
    return hex(sum(1<<i for i,ab in enumerate(C(range(25),2)) if ab not in blue))

for code in codes:
    h,E,at,selectors=suffix(code)
    remaining=list(selectors)
    if monotonic()-begin>254:
        break
    status,payload=checked(h.F,5,12)
    print("coupled interfaces",code,status,
          "proof additions" if status=='excluded' else "elapsed",
          payload if status=='excluded' else round(monotonic()-begin,1),flush=True)
    if status=='excluded':
        continue
    hist=Counter()
    covered=[]
    budget=min(begin+260,monotonic()+47)
    for m in remaining:
        if monotonic()>budget:
            break
        if m in exhausted and not front[m]:
            covered.append(m)
            hist['prefix excluded']+=1
            continue
        F=h.F+[[selectors[m]]]
        status,payload=checked(F,.95,2.2)
        hist[status]+=1
        if status=='excluded':
            covered.append(m)
        elif status=='sat':
            pos=payload
            ys=[next(j for j,z in enumerate(row) if val(z,pos)) for row in at]
            dirty=sum(1<<i for i,e in enumerate(ys[:-1])
                      if any(val(E[c,d],pos) and val(E[c,e],pos) for c,d in C(T[:e],2)))
            compat=[w for w in front[m] if not w&dirty]
            if compat:
                print("FULL 25-VERTEX WITNESS",join(E,at,pos,front[m][compat[0]]),
                      "red K5 = 0, blue AP6 = 0",flush=True)
                raise SystemExit
            assert m not in exhausted
    print("ordered graph splits",code,dict(hist),"covered",len(covered),"of",len(remaining),
          "unexcluded blue Y masks",sorted(set(remaining)-set(covered)),flush=True)
```
