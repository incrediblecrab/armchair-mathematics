```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Test every color placement up to permutations preserving a fixed diagonal,
# for the three 7+7 profiles in which all high semidegrees equal four.
# Use the private-block necessary marking condition, not thinning.
def mask(xs):
    return sum(1 << x for x in xs)

def positions(m):
    return [i for i in range(14) if m >> i & 1]

def allowed(i,j):
    return not ((i < 5 and j >= 8) or (i >= 8 and j < 5))

def diagram(s):
    # Exactly s middle rows are paired left. This also forces exactly
    # s private left rows to be paired to middle columns.
    l = 5-s
    p = tuple(list(range(l)) + list(range(5,5+s)) +
              list(range(l,5)) + list(range(8,8+3-s)) +
              list(range(5+s,8)) + list(range(8+3-s,14)))
    assert len(set(p)) == len(p) == 14 and all(allowed(i,j) for i,j in enumerate(p))
    groups = {}
    def part(i): return 0 if i<5 else 1 if i<8 else 2
    for i,c in enumerate(p):
        groups.setdefault((part(i),part(c)),[]).append(i)
    for counts in product(*(range(len(g)+1) for g in groups.values())):
        if sum(counts)!=7: continue
        low = mask(i for g,x in zip(groups.values(),counts) for i in g[:x])
        yield p,low

def build(p,L,q,local):
    n=14
    pool=IDPool()
    cnf=[]
    def card(xs,lo,hi):
        if len(xs)<lo: cnf.append([]); return
        if lo>0: cnf.extend(CardEnc.atleast(xs,bound=lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi<len(xs): cnf.extend(CardEnc.atmost(xs,bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    def rowlow(i): return bool(L>>i & 1)
    inv = {j:i for i,j in enumerate(p)}
    def collow(c): return not rowlow(inv[c])
    E={(i,j):pool.id(('e',i,j)) for i in range(n) for j in range(n)
       if allowed(i,j) and j!=p[i]}
    for i in range(n):
        d=4-rowlow(i)
        card([v for (x,c),v in E.items() if x==i],d,d)
    for j in range(n):
        d=4-collow(j)
        card([v for (x,c),v in E.items() if c==j],d,d)
    card([v for (x,c),v in E.items() if rowlow(x) and collow(c)],q,q)
    # A perfect matching of size 3 in the low-row/low-column arc block
    # is necessary by strong 3-connectivity (the two vertex classes are disjoint).
    B={e:pool.id(('b',e)) for e in E if rowlow(e[0]) and collow(e[1])}
    for e,b in B.items(): cnf.append([-b,E[e]])
    for i in range(n):
        card([v for (x,c),v in B.items() if x==i],0,1)
        card([v for (x,c),v in B.items() if c==i],0,1)
    card(list(B.values()),3,3)
    if not local: return pool,cnf,E
    alt={e:[] for e in E if not rowlow(e[0]) and not collow(e[1])
         and (max(e)<5 or min(e)>=8)}
    # For a private-private marked (i,c), a tight row subset in its private
    # block or a tight column subset in its private block suffices. Encode
    # local expansion also. Diagonals are present in the bipartite matrix.
    for dual in (False,True):
        T={(c,x) if dual else (x,c):v for (x,c),v in E.items()}
        diag=tuple(inv[i] for i in range(n)) if dual else p
        for g in (list(range(5)),list(range(8,14))):
            for size in range(1,len(g)+1):
                for I in combinations(g,size):
                    fixed={diag[x] for x in I}
                    hits={}
                    for c in range(n):
                        if c in fixed: continue
                        es=[T[x,c] for x in I if (x,c) in T]
                        if not es: continue
                        z=pool.id()
                        for e in es: cnf.append([-e,z])
                        cnf.append([-z]+es)
                        hits[c]=z
                    # |N(I)| = |I| + number of non-diagonal-target columns hit.
                    zs=list(hits.values())
                    card(zs,3,len(zs))
                    tight=pool.id()
                    if len(zs)>3:
                        f=CardEnc.atmost(zs,bound=3,vpool=pool,encoding=EncType.seqcounter)
                        cnf.extend([[-tight]+cl for cl in f.clauses])
                    for x in I:
                        for c in g:
                            e=(c,x) if dual else (x,c)
                            if e not in alt or c in fixed: continue
                            z=pool.id()
                            cnf.append([-z,tight])
                            for y in I:
                                if y!=x and (y,c) in T: cnf.append([-z,-T[y,c]])
                            alt[e].append(z)
    for e,opts in alt.items(): cnf.append([-E[e]]+opts)
    return pool,cnf,E

def exact(a,p,L):
    n=len(p)
    full=(1<<n)-1
    neighborhoods=[0]*(1<<n)
    marked=[0]*n
    for I in range(1,1<<n):
        b=I&-I
        H=neighborhoods[I]=neighborhoods[I^b]|a[b.bit_length()-1]
        if I.bit_count()>n-3: continue
        d=H.bit_count()-I.bit_count()
        if d<3: return None
        if d==3:
            for x in positions(I):
                marked[x] |= a[x] & ~neighborhoods[I^(1<<x)]
    heavy=[(i,c) for i in range(n) if not (L>>i&1)
           for j,c in enumerate(p) if L>>j&1 and a[i]>>c&1]
    return (sum(bool(marked[i]>>c&1) for i,c in heavy),len(heavy))

start=monotonic()
for s in (1,2):
    layouts=list(diagram(s))
    for q in (3,4,5):
        h=7+q
        stats=Counter()
        best=None
        pending=[]
        for p,L in layouts:
            _,clauses,E=build(p,L,q,False)
            with Solver(name='g4',bootstrap_with=clauses) as sol:
                sol.conf_budget(1800)
                raw=sol.solve_limited()
            stats['margin '+str(raw)]+=1
            if raw is not False: pending.append((p,L))
        print("split",s,"q,h",q,h,"layouts",len(layouts),"margin",dict(stats),flush=True)
        for p,L in pending:
            if monotonic()-start>258: break
            _,clauses,E=build(p,L,q,True)
            with Solver(name='g4',bootstrap_with=clauses) as sol:
                sol.conf_budget(1800)
                ok=sol.solve_limited()
                stats['local '+str(ok)]+=1
                if ok:
                    pos=set(x for x in sol.get_model() if x>0)
                    a=[1<<j for j in p]
                    for (i,c),v in E.items():
                        if v in pos: a[i]|=1<<c
                    res=exact(a,p,L)
                    if res is None: stats['expansion failed']+=1
                    else:
                        assert res[1]==h
                        rec=(res[0],L,tuple(a),p)
                        stats['full expansion']+=1
                        if best is None or rec>best: best=rec
                        if res[0]==h:
                            allcert=[]
                            for i in range(14):
                                for c in positions(a[i] ^ (1<<p[i])):
                                    for I in range(1,1<<14):
                                        if not I>>i&1 or I.bit_count()>11: continue
                                        H=O=0
                                        for x in positions(I):
                                            H|=a[x]
                                            if x!=i: O|=a[x]
                                        if H.bit_count()==I.bit_count()+3 and not O>>c&1:
                                            allcert.append((i,c,I))
                                            break
                                    else: raise AssertionError((i,c))
                            print('HIT',rec,'witnesses',allcert,flush=True)
                            raise SystemExit
        print("result",s,q,dict(stats),"best (critical heavy,L,rows,p)",best,flush=True)
        if monotonic()-start>258: raise SystemExit
```
