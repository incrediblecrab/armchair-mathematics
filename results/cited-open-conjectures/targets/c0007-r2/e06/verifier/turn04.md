```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def make(n, k, cap, h):
    V=range(n)
    E=list(combinations(V,2))
    pool=IDPool()
    B={e:pool.id() for e in E}  # true = blue
    F=[]
    def gate(z,w,is_or):
        a=pool.id()
        if is_or:
            F.extend([[-z,a],[-w,a],[z,w,-a]])
        else:
            F.extend([[z,-a],[w,-a],[-z,-w,a]])
        return a
    def card(L,t,mode):
        if mode=='min':
            L,t=[-a for a in L],len(L)-t
        if t<0: F.append([])
        elif t<len(L): F.extend(CardEnc.atmost(L,t,vpool=pool,encoding=EncType.seqcounter).clauses)
    # Exact prefix: the next edge only has to be blue, not itself a prefix.
    # Separately peel one edge from each nonempty group to track the edge bound.
    live=dict(B); peel=dict(B); misses=[]
    for t in range(4):
        nxt={}; rest={}
        for j in V:
            seq=([(i,j) for i in range(j)] if t%2==0 else
                 [(j,i) for i in range(n-1,j,-1)])
            p=q=None
            for e in seq:
                if p is not None:
                    nxt[e]=gate(p,B[e],False)
                if e in live:
                    p=live[e] if p is None else gate(p,live[e],True)
                if e in peel:
                    if q is not None: rest[e]=gate(q,peel[e],False)
                    q=peel[e] if q is None else gate(q,peel[e],True)
            if q is not None: misses.append(-q)
        live,peel=nxt,rest
    F.extend([[-a] for a in live.values()])
    F.extend([[-a] for a in peel.values()])
    assert len(misses)==4*n-10
    excess=n*cap-2*(len(E)-len(misses)+h)
    card(misses,h,'min');card(misses,h,'max')
    extras=[]
    d=n-1-cap
    for i in V:
        inc=[a for e,a in B.items() if i in e]
        s=[pool.id() for _ in range(excess)]
        for a,b in zip(s,s[1:]): F.append([-b,a])
        # deg_blue(i) = d + number of true entries in s
        L=inc+[-a for a in s]
        card(L,d+excess,'min');card(L,d+excess,'max')
        extras+=s
    card(extras,excess,'min');card(extras,excess,'max')
    cliques=[[B[e] for e in combinations(S,2)] for S in combinations(V,k)]
    return E,B,F,cliques

def counts(n,k,E,B,m):
    red={e for e in E if B[e] not in m}
    return (sum(all(e in red for e in combinations(S,2)) for S in combinations(range(n),k)),
            sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(n),6)))

for h in (2,1,0):
    E,B,F,K=make(25,5,17,h)
    for withK in (False,True):
        with Solver(name='cadical195',bootstrap_with=F+(K if withK else [])) as s:
            start=monotonic()
            s.conf_budget(400000 if withK else 120000)
            ans=s.solve_limited()
            print('red edges',210+h,'K5 forbidden',withK,'status',ans,
                  'seconds',round(monotonic()-start,1),flush=True)
            if ans is True:
                m=set(s.get_model())
                print('red mask',hex(sum(1<<i for i,e in enumerate(E) if B[e] not in m)),
                      'counts',counts(25,5,E,B,m),flush=True)
            if ans is False: break
```
