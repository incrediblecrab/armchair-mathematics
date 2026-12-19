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
names = ('dual_order','direct_emb','dual_emb','direct_one','dual_one',
         'direct_pair','dual_pair')
switch = {name:pool.id() for name in names}
def clause(*xs):
    s = set(xs)
    if T not in s and not any(-a in s for a in s):
        F.append(sorted(s-{-T}))

def row(p,i):
    return p[i] if 0 <= i < len(p) else ()

def ge(r,v):
    return T if v <= 0 else r[v-1] if v <= len(r) else -T

def growth(p,g=()):
    for i,(r,s) in enumerate(zip(p,p[1:])):
        for a in range(len(r)+1):
            b = (len(s) if a else 0) if not i else mac(a,i)-(i>=3 and a>0)
            clause(*g,ge(r,a+1),-ge(s,b+1))

def reflect(p,c):
    return [tuple(-ge(row(p,i),a) for a in range(cap,0,-1))
            for i,cap in reversed(tuple(enumerate(c)))]

def link(p,ds,g):
    if T in g:
        return
    c = ci(ds)
    for k,r in enumerate(p):
        clause(*g,-ge(r,(c[k] if k<len(c) else 0)+1))
    growth(reflect(p,c),g)

def optional(p,side):
    for s in range(1,min(4,len(p[1]))+1):
        base = (-ge(p[1],s),ge(p[1],s+1))
        link(p,(4,)*s,base+(-switch[side+'_emb'],))
        for d in (2,3):
            link(p,(d,)+(4,)*(s-1),
                 base+(ge(row(p,d),comb(s+d-1,d)),-switch[side+'_one']))
        if s<2:
            continue
        r = row(p,2)
        N = comb(s+1,2)
        g = base+(-switch[side+'_pair'],)
        regular = pool.id()
        link(p,(2,2)+(4,)*(s-2),g+(ge(r,N-1),-regular))
        c = ci((4,)*(s-1))
        for t in range(2,N+1):
            cond = g+(ge(r,N-t+1),regular)
            if t>s:
                clause(*cond)
                break
            b = ci((4,)*(s-t))
            for k,rr in enumerate(p):
                cap = (c[k] if k<len(c) else 0)+(b[k-1] if 1<=k<=len(b) else 0)
                clause(*cond,-ge(rr,cap+1))

def wt(u):
    return (u&3).bit_count()+2*int(bool(u&4))

E,D = {},{}
for u,t in product(range(8),range(1,8)):
    if u&t:
        continue
    c = ci((wt(t),4,4,4))
    p = E[u,t] = [tuple(pool.id() for _ in range(cap)) for cap in c]
    for r in p:
        for x,y in zip(r,r[1:]):
            clause(-y,x)
    q = D[7^(u|t),t] = reflect(p,c)
    for h,side in ((p,'direct'),(q,'dual')):
        growth(h)
        optional(h,side)

for family in (E,D):
    for (u,t),p in family.items():
        rest = 7^(u|t)
        if rest:
            z,y = family[u,t|rest],family[u|t,rest]
            for k,r in enumerate(z):
                a,b = row(p,k),row(y,k-wt(t))
                for i,j in product(range(len(a)+1),range(len(b)+1)):
                    clause(-ge(a,i),-ge(b,j),ge(r,i+j))
                    clause(ge(a,i+1),ge(b,j+1),-ge(r,i+j+1))
        for (v,w),q in family.items():
            if (v,w)==(u,t) or u&v!=u or w&t!=w:
                continue
            g = () if family is E else (-switch['dual_order'],)
            for k,r in enumerate(q):
                for i,x in enumerate(r,1):
                    clause(*g,-x,ge(row(p,k),i))

A = E[0,7]
for k in range(4):
    clause(ge(A[k],comb(k+3,3)))
clause(-ge(A[4],16))

# Positive control: an actual box monomial quotient with no equations below
# four. Kill the lexicographically largest 16 surviving degree-four terms.
box = sorted(product(range(4),repeat=4))
bad = sorted((a for a in box if sum(a)==4),reverse=True)[:16]
std = {a for a in box if not any(all(bi<=ai for bi,ai in zip(b,a)) for b in bad)}
def control(u,t):
    # Choose the relation x_1*x_1*x_1^2. The trace kills x_1^wt(t).
    h = [0]*len(E[u,t])
    for a in box:
        if a[0]<wt(t) and (a[0]+wt(u),*a[1:]) in std:
            h[sum(a)] += 1
    return h
pins = []
for key,p in E.items():
    for r,a in zip(p,control(*key)):
        pins += [ge(r,a),-ge(r,a+1)]
with Solver(name='cadical153',bootstrap_with=F) as s:
    ok = s.solve(assumptions=pins+list(switch.values()))
    print("Explicit monomial control: length",len(std),"h",control(0,7),
          "passes every constraint:",ok,flush=True)
    assert ok

F.extend(CardEnc.equals([x for r in A for x in r],101,vpool=pool,
                        encoding=EncType.cardnetwrk).clauses)
tests = [(),('dual_order',),('dual_order','direct_emb','dual_emb'),
         ('dual_order','direct_one','dual_one'),
         ('dual_order','direct_emb','dual_emb','direct_one','dual_one'),
         ('direct_pair',),('dual_pair',),('direct_pair','dual_pair'),
         tuple(n for n in names if n!='dual_order'),names]
with Solver(name='cadical153',bootstrap_with=F) as s:
    for on in tests:
        a = [switch[n] if n in on else -switch[n] for n in names]
        s.conf_budget(30000)
        res = s.solve_limited(assumptions=a)
        print("Enabled",on,"SAT?",res,flush=True)
        if res is False:
            core = set(s.get_core() or [])
            print("  sufficient positive switches:",[n for n in names if switch[n] in core],flush=True)
        if res is True:
            model = set(s.get_model())
            print("  h(A):",tuple(sum(x in model for x in r) for r in A),flush=True)
```
