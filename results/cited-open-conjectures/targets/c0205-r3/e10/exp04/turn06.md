```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Remove uniform-degree assumptions. For q=3-t combine both necessary
# properties of the SAME witness: localization and the mixed-shore rule.
n,F=14,16383
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def mask(g): return sum(1<<i for i in g)
def zone(x): return int(x>=5)+int(x>=8)
def tasks(s,a,t):
    l=5-s
    p=tuple([*range(l),*range(5,5+s),*range(l,5),*range(8,11-s),
             *range(5+s,8),*range(11-s,14)])
    groups={}
    for i,c in enumerate(p): groups.setdefault((zone(i),zone(c)),[]).append(i)
    for gt in ([None] if not t else groups):
        T=0 if gt is None else 1<<groups[gt][-1]
        gs={k:[i for i in g if not (T>>i&1)] for k,g in groups.items()}
        for ns in product(*(range(1+len(g)) for g in gs.values())):
            if sum(ns)!=a: continue
            w=1
            if a==n-a-t:
                d=dict(zip(gs,ns))
                rev=tuple(len(g)-d[y,x] for (x,y),g in gs.items())
                if rev<ns: continue
                w+=int(ns!=rev)
            A=mask(i for g,h in zip(gs.values(),ns) for i in g[:h])
            yield s,p,A,T,w

def formula(p,A,T,q):
    B=F^A^T
    pool=IDPool()
    f=[]
    def card(xs,lo,hi):
        if len(xs)<lo or hi<lo: f.append([]);return
        if lo: f.extend(CardEnc.atleast(xs,bound=lo,vpool=pool).clauses)
        if hi<len(xs):
            f.extend(CardEnc.atmost(xs,bound=hi,vpool=pool,encoding=(
                EncType.pairwise if hi==1 else EncType.seqcounter)).clauses)
    ed={(x,y):pool.id(('e',x,y)) for x in range(n) for y in range(n)
        if x!=y and abs(zone(x)-zone(p[y]))<=1}
    ll={e:z for e,z in ed.items() if A>>e[0]&B>>e[1]&1}
    hh={e:[] for e in ed if not (A>>e[0]&1 or B>>e[1]&1)}
    # Forest only, not the stronger component bound from the research log.
    hmax=n+T.bit_count()-1
    mmax=3*(n-T.bit_count())+hmax-q
    hmin=max(n-A.bit_count(),n-B.bit_count())+3*T.bit_count()+q
    card([ed[e] for e in hh],hmin,hmax)
    card(list(ll.values()),q,q)
    for i in range(n):
        for dual,low in ((0,A),(1,B)):
            deg=3 if low>>i&1 else 4
            hi=deg if deg==3 else deg+mmax-(3*n+n-low.bit_count())
            card([v for e,v in ed.items() if e[dual]==i],deg,hi)
            card([v for e,v in ll.items() if e[dual]==i],0,1)
    # Safe simultaneous row+column transposition lex-leaders. Order low
    # contacts first; no additional, potentially incompatible sort order.
    order=sorted(ed,key=lambda e:(0 if e in ll else 1 if e in hh else 2,e))
    groups={}
    for x,c in enumerate(p):
        groups.setdefault((zone(x),zone(c),bool(A>>x&1),bool(B>>x&1)),[]).append(x)
    for g in groups.values():
        for u,v in zip(g,g[1:]):
            def sw(x): return v if x==u else u if x==v else x
            chain=0
            for i,j in order:
                x,y=ed[i,j],ed[sw(i),sw(j)]
                if x==y: continue
                pre=[-chain] if chain else []
                f.append(pre+[-x,y])
                z=pool.id()
                f.extend((pre+[-x,-y,z],pre+[x,y,z]))
                chain=z
    for dual in (False,True):
        E={(y,x) if dual else (x,y):z for (x,y),z in ed.items()}
        LA,LB=(B,A) if dual else (A,B)
        out=[mask(j for j in range(n) if (i,j) in E) for i in range(n)]
        inc=[mask(i for i in range(n) if (i,j) in E) for j in range(n)]
        hits={}
        def hit(I,c):
            k=I,c
            if k not in hits:
                xs=[E[x,c] for x in bits(I&inc[c])]
                if len(xs)<2: z=xs[0] if xs else 0
                else:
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
                    if not I&~LA or (I&LA and (LB&~I).bit_count()>2): continue
                    elig=set()
                    for ss in combinations(bits(F^I),2):
                        S=mask(ss)
                        W=F^I^S
                        if I&LA and W&LB: continue
                        if any(not inc[c]&I or not out[c]&W for c in ss): continue
                        # Zero the crossing rectangle before choosing its
                        # sole heavy entry. Track rows/columns short by one.
                        xr=yc=-1
                        forced=0
                        for x in ii:
                            m=out[x]&~W
                            if LA>>x&1:
                                h=(m&~LB).bit_count()
                                if h+bool(m&LB)<3: break
                                forced+=int(h<3)
                            elif m.bit_count()<4:
                                if m.bit_count()<3 or xr!=-1: break
                                xr=x
                        else:
                            for y in bits(W):
                                m=inc[y]&~I
                                if LB>>y&1:
                                    h=(m&~LA).bit_count()
                                    if h+bool(m&LA)<3: break
                                    forced+=int(h<3)
                                elif m.bit_count()<4:
                                    if m.bit_count()<3 or yc!=-1: break
                                    yc=y
                            else:
                                if forced>q: continue
                                for x in bits((I&~LA) if xr==-1 else 1<<xr):
                                    js=W&~LB&out[x]
                                    if yc!=-1: js &= 1<<yc
                                    elig.update((x,y) for y in bits(js))
                    if not elig: continue
                    zs=[z for c in bits(F^I) if (z:=hit(I,c))]
                    card(zs,3,len(zs))
                    tight=pool.id()
                    if len(zs)>3:
                        f.extend([[-tight]+cl for cl in
                                  CardEnc.atmost(zs,bound=3,vpool=pool).clauses])
                    for x,y in sorted(elig):
                        z=hit(I^(1<<x),y)
                        w=tight
                        if z:
                            w=pool.id()
                            f.extend(([-w,tight],[-w,-z]))
                        hh[(y,x) if dual else (x,y)].append(w)
    for e,ws in hh.items(): f.append([-ed[e]]+ws)
    return f,ed

def verify(ed,pos,p,A,T):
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
        assert len(cert)==sum(m.bit_count()-1 for m in a)
        for i in range(n):
            assert not (a[i].bit_count()==4 and sum(m>>i&1 for m in a)==4)
        print("HIT k=3 A,T",A,T,"rows",tuple(mask(p[j] for j in bits(m)) for m in a),
              "matching",p,"cert (row,column):tight-row-mask",sorted(cert.items()),flush=True)
        raise SystemExit
    return fail

def trial(t,budget):
    s,p,A,T,w=t
    f,ed=formula(p,A,T,3-T.bit_count())
    with Solver(name='cadical195',bootstrap_with=f) as sol:
        while True:
            sol.conf_budget(budget)
            ok=sol.solve_limited()
            if ok is not True: return ok
            for I,H in verify(ed,set(sol.get_model()),p,A,T):
                sol.add_clause([z for (x,y),z in ed.items() if I>>x&1 and not H>>y&1])

start=monotonic()
stats=Counter()
for tsize in (0,1):
    todo=sorted([t for a in ((5,6,7) if not tsize else (6,))
                 for s in (1,2) for t in tasks(s,a,tsize)],key=lambda t:(t[2],t[0],t[3]))
    print('t',tsize,'layout totals by (a,s)',dict(Counter(
        (A.bit_count(),s) for s,p,A,T,w in todo for _ in range(w))),flush=True)
    for budget in (1800,12000,70000,250000):
        pend=[]
        for j,t in enumerate(todo):
            if monotonic()-start>258:
                pend.extend(todo[j:])
                break
            s,p,A,T,w=t
            if trial(t,budget) is False: stats[tsize,A.bit_count(),s]+=w
            else: pend.append(t)
        todo=pend
        print('budget',budget,'excluded weighted (t,a,s)',dict(stats),'outstanding reps',
              len(todo),'seconds',round(monotonic()-start,1),flush=True)
        if not todo or monotonic()-start>258: break
    if len(todo)<100:
        print("remaining (s,A,T)",[(s,A,T) for s,p,A,T,w in todo],flush=True)
    if monotonic()-start>258: break
```
