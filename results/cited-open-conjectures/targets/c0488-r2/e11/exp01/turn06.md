```python
from math import comb
from itertools import product
from functools import cache
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k+1-d):k+1]) for k in range(len(c)+d-1)]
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

pool = IDPool()
T = pool.id()
F = [[T]]
labels = {}
def group(*label):
    x = pool.id()
    labels[x] = label
    return -x

def add(*xs):
    s = set(xs)
    if T not in s and not any(-a in s for a in s):
        F.append(sorted(s-{-T}))

def row(p,i):
    return p[i] if 0<=i<len(p) else ()

def ge(r,v):
    return T if v<=0 else r[v-1] if v<=len(r) else -T

def growth(p,g):
    for i,(r,s) in enumerate(zip(p,p[1:])):
        for a in range(len(r)+1):
            b = (len(s) if a else 0) if not i else mac(a,i)-int(i>=3 and a>0)
            add(*g,ge(r,a+1),-ge(s,b+1))

def reflect(p,c):
    return [tuple(-ge(row(p,k),a) for a in range(cap,0,-1))
            for k,cap in reversed(tuple(enumerate(c)))]

def wt(u):
    return (u&3).bit_count()+2*int(bool(u&4))

E = {}
splits = set()
for o in ((1,2,4),(4,2,1)):
    for i in range(3):
        u = sum(o[:i])
        for j in range(i+1,4):
            t = sum(o[i:j])
            if (u,t) not in E:
                c = ci((wt(t),4,4,4))
                p = E[u,t] = [tuple(pool.id() for _ in range(cap)) for cap in c]
                for r in p:
                    for x,y in zip(r,r[1:]):
                        add(-y,x)
                v = reflect(p,c)
                for side,h in [('p',p),('v',v)]:
                    growth(h,(group('growth',u,t,side),))
                for s in range(1,min(4,len(v[1]))+1):
                    for d in (2,3):
                        ds = (d,)+(4,)*(s-1)
                        if ds == (wt(t),4,4,4) or (s==3 and wt(t)==1 and d==4):
                            continue
                        g = (group('extra-reflection',u,t,s,d),-ge(v[1],s),
                             ge(v[1],s+1),ge(row(v,d),comb(s+d-1,d)))
                        b = ci(ds)
                        for k,r in enumerate(v):
                            add(*g,-ge(r,(b[k] if k<len(b) else 0)+1))
                        growth(reflect(v,b),g)
            for k in range(i+1,j):
                splits.add((u,sum(o[i:k]),sum(o[k:j])))

for u,t,w in sorted(splits):
    g = group('split',u,t,w)
    z,x,y = E[u,t|w],E[u,t],E[u|t,w]
    for k,r in enumerate(z):
        a,b = row(x,k),row(y,k-wt(t))
        for i,j in product(range(len(a)+1),range(len(b)+1)):
            add(g,-ge(a,i),-ge(b,j),ge(r,i+j))
            add(g,ge(a,i+1),ge(b,j+1),-ge(r,i+j+1))
for (u,t),p in E.items():
    for (v,w),q in E.items():
        if (v,w)!=(u,t) and u&v==u and w&t==w:
            g = group('quotient',(u,t),(v,w))
            for k,r in enumerate(q):
                for i,x in enumerate(r,1):
                    add(g,-x,ge(row(p,k),i))

A = E[0,7]
for k in range(4):
    add(ge(A[k],comb(k+3,3)))
add(-ge(A[4],16))
F.extend(CardEnc.equals([x for r in A for x in r],101,vpool=pool,
                        encoding=EncType.cardnetwrk).clauses)
with Solver(name='cadical153',bootstrap_with=F) as sol:
    core = sorted(labels)
    assert not sol.solve(assumptions=core)
    core = sorted(sol.get_core())
    print("Initial core size",len(core),flush=True)
    for x in list(core):
        if x not in core:
            continue
        test = [y for y in core if y!=x]
        if not sol.solve(assumptions=test):
            core = sorted(sol.get_core() or [])
    print("Inclusion-minimal groups, in addition to unary caps and A's constraints:")
    for x in core:
        print(labels[x])
    print("Total",len(core))
```
