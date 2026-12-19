```python
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

stars = [
    (770,197,50,1008,12,12,10,10,9,9),
    (770,197,50,1008,12,12,10,266,137,9),
    (770,197,50,1008,12,76,42,10,9,9),
    (770,197,50,1008,12,76,42,266,137,9),
]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def append(g,m):
    return tuple(s | ((m>>u&1)<<len(g)) for u,s in enumerate(g)) + (m,)

def p6(g):
    # Independent induced-subset test, using degrees AND connectivity.
    for T in combinations(range(len(g)),6):
        w = sum(1<<u for u in T)
        d = [(g[u]&w).bit_count() for u in T]
        if d.count(1)!=2 or d.count(2)!=4:
            continue
        z = 1<<T[0]
        while True:
            k = z
            for u in bits(z):
                k |= g[u]&w
            if k==z:
                break
            z=k
        if z==w:
            return True
    return False

def run(g):
    P = [s|1<<u for u,s in enumerate(g)]
    cap = [6-s.bit_count() for s in g]
    rows = [m for m in range(1,1024) if m.bit_count()<=6
            and all(cap[u] for u in bits(m)) and not p6(append(g,m))]
    pool=IDPool()
    top=pool.id('true')
    y={m:pool.id(('row',m)) for m in rows}
    cnf=[[top]]
    def gate(name,cls):
        a=pool.id(('enable',name))
        cnf.extend([-a]+list(c) for c in cls)
        return a
    def atmost(xs,b):
        if len(xs)<=b: return []
        return CardEnc.atmost(xs,b,vpool=pool).clauses

    bad=[]
    for m,k in combinations(rows,2):
        h=append(g,m)
        if p6(append(h,k)) and (max(m.bit_count(),k.bit_count())==6
                                 or p6(append(h,k|(1<<10)))):
            bad.append([-y[m],-y[k]])
    pair=gate('pair',bad)
    deg=gate('deg',[cl for u,c in enumerate(cap)
                    for cl in atmost([y[m] for m in rows if m>>u&1],c)])
    foldreq=[(u,w) for u,w in product(range(10),repeat=2)
             if u!=w and not g[u]&~P[w]]
    fold=gate('fold',[[y[m] for m in rows if m>>u&1 and not(m>>w&1)]
                      for u,w in foldreq])
    # At (24,6,17), every non-v-neighbor outside the star belongs to H.
    # Each additional distinct row seeing x but not v costs a slot in X.
    xr=[y[m] for m in rows if m&3==2]
    xb={s:gate(('X',s),atmost(xr,s-3)) for s in (3,4,5)}
    order=gate('order24',atmost([y[m] for m in rows if not m&1],11))

    cops=list(combinations_with_replacement(range(10),3))
    ix={c:k for k,c in enumerate(cops)}
    moves=[sorted({ix[tuple(sorted(d))] for d in product(*(bits(P[u]) for u in c))})
           for c in cops]
    occ=[sum(1<<u for u in set(c)) for c in cops]
    safe=[1023 & ~(P[a]|P[b]|P[c]) for a,b,c in cops]
    outside={(k,u):tuple(y[m] for m in rows if m>>u&1 and not (m&occ[k]))
             for k in range(len(cops)) for u in range(10)}
    @lru_cache(None)
    def combine(is_and,args):
        ident,zero=(top,-top) if is_and else (-top,top)
        if zero in args: return zero
        zs=[z for z in args if z!=ident]
        if not zs: return ident
        if len(zs)==1: return zs[0]
        a=pool.id()
        if is_and: cnf.extend([-a,z] for z in zs)
        else: cnf.append([-a]+zs)
        return a
    @lru_cache(None)
    def position(k,u,h):
        if not(safe[k]>>u&1): return -top
        if h==0: return top
        return combine(True,tuple(sorted({reply(d,u,h) for d in moves[k]})))
    @lru_cache(None)
    def reply(d,u,h):
        inside=P[u]&safe[d]
        if h==1 and inside: return top
        a=set(outside[d,u])
        a.update(position(d,w,h-1) for w in bits(inside))
        return combine(False,tuple(sorted(a)))

    start=ix[0,1,2]
    horizon=[position(start,3,h) for h in range(5)]
    tests=[
        ('individual rows',[]),
        ('pair',[pair]),
        ('degree',[deg]),
        ('pair+degree',[pair,deg]),
        ('pair+fold',[pair,fold]),
        ('degree+fold',[deg,fold]),
        ('pair+degree+fold (no order bound)',[pair,deg,fold]),
    ]+[(f'order24 |X|<={s}',[pair,deg,fold,order,xb[s]]) for s in (3,4,5)]
    print('outside row types',len(rows),'path-only incompatible pairs',len(bad),
          'fold obligations',foldreq,flush=True)
    with Solver(name='glucose42',bootstrap_with=cnf) as S:
        for name,assume in tests:
            for h,z in enumerate(horizon):
                if not S.solve(assumptions=assume+[z]):
                    break
            else:
                h='>4'
            print(name,': first impossible survival horizon',h,flush=True)
    combine.cache_clear()
    position.cache_clear()
    reply.cache_clear()

for i,g in enumerate(stars,1):
    print('STAR',i,flush=True)
    run(g)
```
