```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Exact localization of criticality for the whole order-14 template.
# Work with the matrix INCLUDING the matching. A witness is a rectangle
# I x J containing just e, |I|+|J|=12. Every nonempty zero rectangle in
# an expanding matrix has dimension sum <=11. If a planted zero A x B
# (dimension sum 11) meets I and J in BOTH coordinates, uncross into
# (I intersect A) x (J union B) and (I union A) x (J intersect B).
# Their sums total 23. At most one contains e; it has sum >=12, and a
# shore contained in a single private group. If neither plant meets both
# coordinates, either a shore is in a single group, or the rectangle is
# in one diagonal square. Check the latter shapes with minimum degree 4.
n=14
F=(1<<n)-1
def mask(g): return sum(1<<x for x in g)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def zone(x): return int(x>=5)+int(x>=8)

shapes=Counter()
for I,J in product(product(range(6),range(4),range(7)),repeat=2):
    if sum(I)+sum(J)!=12 or min(sum(I),sum(J))==0: continue
    if sum(bool(t) for t in I)<=1 or sum(bool(t) for t in J)<=1: continue
    if I[0]*J[2] or I[2]*J[0]: continue
    side=0 if I[0] else 2
    assert I[side] and J[side] and not (I[2-side] or J[2-side])
    width=8 if side==0 else 9
    # Private rows/columns need four entries inside this square; at
    # most one of each may count the sole entry inside the rectangle.
    if width-sum(J)+int(I[side]==1)>=4 and width-sum(I)+int(J[side]==1)>=4:
        shapes[side]+=1
print("unlocalized degree-compatible witness shapes",dict(shapes),flush=True)
assert not shapes

def layouts(s):
    l=5-s
    p=tuple([*range(l),*range(5,5+s),*range(l,5),*range(8,11-s),
             *range(5+s,8),*range(11-s,14)])
    groups={}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c)),[]).append(i)
    for ns in product(*(range(1+len(g)) for g in groups.values())):
        if sum(ns)!=7: continue
        d=dict(zip(groups,ns))
        rev=tuple(len(g)-d[y,x] for (x,y),g in groups.items())
        if ns<=rev: yield s,mask(i for g,a in zip(groups.values(),ns) for i in g[:a]),p,1+(ns!=rev)

def build(L,p,q):
    pool=IDPool()
    f=[]
    def card(xs,lo,hi):
        if len(xs)<lo: f.append([]);return
        if lo: f.extend(CardEnc.atleast(xs,bound=lo,vpool=pool).clauses)
        if hi<len(xs):
            f.extend(CardEnc.atmost(xs,bound=hi,vpool=pool,
                                    encoding=EncType.pairwise if hi==1 else EncType.seqcounter).clauses)
    ed={(x,y):pool.id(('e',x,y)) for x in range(n) for y in range(n)
        if x!=y and abs(zone(x)-zone(p[y]))<=1}
    B=F^L
    for i in range(n):
        low=L>>i&1
        card([z for (x,y),z in ed.items() if x==i],4-low,4-low)
        card([z for (x,y),z in ed.items() if y==i],3+low,3+low)
    ll={e:z for e,z in ed.items() if (L>>e[0]&B>>e[1])&1}
    card(list(ll.values()),q,q)
    match={e:pool.id() for e in ll}
    card(list(match.values()),3,3)
    for e,z in match.items(): f.append([-z,ll[e]])
    for i in range(n):
        for h in (0,1): card([z for e,z in match.items() if e[h]==i],0,1)
    heavy={e:[] for e in ed if (B>>e[0]&L>>e[1])&1}
    groups={}
    for i,c in enumerate(p):
        groups.setdefault((zone(i),zone(c),L>>i&1),[]).append(i)
    for g in groups.values():
        if len(g)<2: continue
        prev=None
        for x in g:
            h=L>>x&1
            es=[ed[e] for e in heavy if e[h]==x]
            deg=[]
            for j in range(1,min(4,len(es))+1):
                z=pool.id()
                f.extend([[-z]+cl for cl in CardEnc.atleast(es,bound=j,vpool=pool).clauses])
                f.extend([[z]+cl for cl in CardEnc.atmost(es,bound=j-1,vpool=pool).clauses])
                if prev is not None: f.append([-z]+prev[j-1:j])
                deg.append(z)
            prev=deg
    for dual in (False,True):
        T={(y,x) if dual else (x,y):z for (x,y),z in ed.items()}
        G=L if dual else B
        H=F^G
        hits={}
        def hit(I,c):
            k=I,c
            if k not in hits:
                xs=[T[x,c] for x in bits(I) if (x,c) in T]
                z=0
                if len(xs)==1: z=xs[0]
                if len(xs)>1:
                    z=pool.id()
                    f.extend([[-v,z] for v in xs])
                    f.append([-z]+xs)
                hits[k]=z
            return hits[k]
        for side in range(3):
            g=[i for i in range(n) if zone(p[i] if dual else i)==side]
            for size in range(2,len(g)+1):
                for ii in combinations(g,size):
                    I=mask(ii)
                    if not I&G or not (F^I)&H: continue
                    zs=[z for c in bits(F^I) if (z:=hit(I,c))]
                    card(zs,3,len(zs))
                    tight=pool.id()
                    if len(zs)>3:
                        f.extend([[-tight]+cl for cl in CardEnc.atmost(zs,bound=3,vpool=pool).clauses])
                    for x in bits(G&I):
                        for c in bits(H&~I):
                            if (x,c) not in T: continue
                            z=hit(I^(1<<x),c)
                            w=tight
                            if z:
                                w=pool.id()
                                f.extend(([-w,tight],[-w,-z]))
                            heavy[(c,x) if dual else (x,c)].append(w)
    for e,ws in heavy.items(): f.append([-ed[e]]+ws)
    return f,ed

def verify(ed,pos,p):
    a=[1<<i for i in range(n)]
    for (x,y),v in ed.items():
        if v in pos: a[x]|=1<<y
    unions=[0]*(1<<n)
    fail=[]
    cert={}
    for I in range(1,1<<n):
        b=I&-I
        H=unions[I]=unions[I^b]|a[b.bit_length()-1]
        if I.bit_count()>11: continue
        d=H.bit_count()-I.bit_count()
        if d<3: fail.append((I,H))
        if d==3:
            for x in bits(I):
                for y in bits(a[x]&~unions[I^(1<<x)]&~I):
                    cert.setdefault((x,p[y]),I)
    if not fail:
        assert len(cert)==49
        print("HIT k=3 matrix",tuple(mask(p[j] for j in bits(m)) for m in a),
              "matching",p,"cert (row,column):tight-row-mask",sorted(cert.items()),flush=True)
        raise SystemExit
    return fail

def trial(p,L,q,budget):
    f,ed=build(L,p,q)
    with Solver(name='cadical195',bootstrap_with=f) as sol:
        while True:
            sol.conf_budget(budget)
            ok=sol.solve_limited()
            if ok is not True: return ok
            for I,H in verify(ed,set(sol.get_model()),p):
                sol.add_clause([z for (x,y),z in ed.items() if I>>x&1 and not H>>y&1])

ts=sorted([t for s in (1,2) for t in layouts(s)],key=lambda t:(t[1],t[0]))
start=monotonic()
todo=[(q,t) for t in ts for q in (4,5)]
stats=Counter()
for budget in (2500,12000,50000,180000):
    pend=[]
    for j,(q,t) in enumerate(todo):
        s,L,p,w=t
        if monotonic()-start>258:
            pend.extend(todo[j:])
            break
        if trial(p,L,q,budget) is False: stats[q,s]+=w
        else: pend.append((q,t))
    todo=pend
    print("budget",budget,"excluded weighted (q,split)",dict(stats),
          "remaining reps",len(todo),"seconds",round(monotonic()-start,1),flush=True)
    if not todo or monotonic()-start>258: break
for q,s in product((4,5),(1,2)):
    print("remaining",q,s,[t[1] for qq,t in todo if qq==q and t[0]==s],flush=True)
```
