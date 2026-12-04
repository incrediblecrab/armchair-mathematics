```python
from math import comb
from itertools import permutations
from functools import cache
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k-d+1):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def mac(a,i):
    v = 0
    for j in range(i,0,-1):
        if not a:
            break
        k = j
        while comb(k+1,j) <= a:
            k += 1
        a -= comb(k,j)
        v += comb(k+1,j+1)
    return v

def wt(u):
    return (u&3).bit_count()+2*int(bool(u&4))

def trial(orders, comparisons, sides):
    pool = IDPool()
    T = pool.id()
    F = [[T]]
    def add(*xs):
        s = set(xs)
        if T not in s and not any(-a in s for a in s):
            F.append(sorted(s-{-T}))
    def row(p,i):
        return p[i] if 0<=i<len(p) else ()
    def ge(r,v):
        return T if v<=0 else r[v-1] if v<=len(r) else -T
    def growth(p,g=()):
        for i,(r,s) in enumerate(zip(p,p[1:])):
            for a in range(len(r)+1):
                b = (len(s) if a else 0) if not i else mac(a,i)-(i>=3 and a>0)
                add(*g,ge(r,a+1),-ge(s,b+1))
    def reflect(p,c):
        return [tuple(-ge(row(p,k),a) for a in range(cap,0,-1))
                for k,cap in reversed(tuple(enumerate(c)))]
    def link(p,ds,g):
        if T in g:
            return
        c = ci(ds)
        for k,r in enumerate(p):
            add(*g,-ge(r,(c[k] if k<len(c) else 0)+1))
        growth(reflect(p,c),g)
    def optional(p):
        for s in range(1,min(4,len(p[1]))+1):
            for d in (2,3):
                g = (-ge(p[1],s),ge(p[1],s+1),ge(row(p,d),comb(s+d-1,d)))
                link(p,(d,)+(4,)*(s-1),g)
    E = {}
    splits = set()
    for order in orders:
        for i in range(3):
            u = sum(order[:i])
            for j in range(i+1,4):
                t = sum(order[i:j])
                if (u,t) not in E:
                    c = ci((wt(t),4,4,4))
                    p = E[u,t] = [tuple(pool.id() for _ in range(cap)) for cap in c]
                    for r in p:
                        for x,y in zip(r,r[1:]):
                            add(-y,x)
                    v = reflect(p,c)
                    growth(p)
                    growth(v)
                    if 'p' in sides:
                        optional(p)
                    if 'v' in sides:
                        optional(v)
                for k in range(i+1,j):
                    splits.add((u,sum(order[i:k]),sum(order[k:j])))
    for u,t,w in sorted(splits):
        z,x,y = E[u,t|w],E[u,t],E[u|t,w]
        for k,r in enumerate(z):
            a,b = row(x,k),row(y,k-wt(t))
            for i in range(len(a)+1):
                for j in range(len(b)+1):
                    add(-ge(a,i),-ge(b,j),ge(r,i+j))
                    add(ge(a,i+1),ge(b,j+1),-ge(r,i+j+1))
    if comparisons:
        for (u,t),p in E.items():
            for (v,w),q in E.items():
                if (v,w)!=(u,t) and u&v==u and w&t==w:
                    for k,r in enumerate(q):
                        for i,x in enumerate(r,1):
                            add(-x,ge(row(p,k),i))
    A = E[0,7]
    for k in range(4):
        add(ge(A[k],comb(k+3,3)))
    add(-ge(A[4],16))
    F.extend(CardEnc.equals([x for r in A for x in r],101,vpool=pool,
                            encoding=EncType.cardnetwrk).clauses)
    with Solver(name='cadical153',bootstrap_with=F) as s:
        s.conf_budget(30000)
        res = s.solve_limited()
    return res,len(E),len(splits)

orders = list(permutations((1,2,4)))
for indices in [(0,), (1,), (4,), (0,2), (0,1), (0,4), (0,5),
                (0,1,4), (0,2,4,5), tuple(range(6))]:
    oo = [orders[i] for i in indices]
    for comparisons in (False,True):
        answer = trial(oo,comparisons,'pv')
        print('orders',indices,'quotient comparisons',comparisons,
              'SAT / nodes / sums',answer,flush=True)
        if answer[0] is False and len(indices)<=2:
            for sides in ('p','v'):
                print('  only supplementary links on',sides,
                      trial(oo,comparisons,sides),flush=True)
```
