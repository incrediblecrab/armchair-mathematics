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
        c = [sum(c[max(0,k-d+1):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def growth(n,i):
    v = 0
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        n -= comb(k,j)
        v += comb(k+1,j+1)
    return v

pool = IDPool()
one = pool.id()
clauses = [[one]]
def add(*xs):
    s = set(xs)
    if one in s or any(-x in s for x in s):
        return
    s.discard(-one)
    clauses.append(list(s))

def row(p,k):
    return p[k] if 0 <= k < len(p) else ()

def ge(r,t):
    return one if t<=0 else r[t-1] if t<=len(r) else -one

def gr(p,guard=()):
    for i,(r,s) in enumerate(zip(p,p[1:])):
        for a in range(len(r)+1):
            b = (len(s) if a else 0) if i==0 else growth(a,i)-int(i>=3 and a>0)
            add(*guard,ge(r,a+1),-ge(s,b+1))

def rev(p,c):
    return [tuple(-ge(row(p,k),a) for a in range(cap,0,-1))
            for k,cap in reversed(list(enumerate(c)))]

def caplink(p,ds,guard):
    if one in guard:
        return
    c = ci(ds)
    for k,r in enumerate(p):
        add(*guard,-ge(r,(c[k] if k<len(c) else 0)+1))
    gr(rev(p,c),guard)

def small_links(p):
    for s in range(1,min(4,len(row(p,1)))+1):
        # If the embedding dimension is s, eliminate the other linears.
        base = (-ge(p[1],s),ge(p[1],s+1))
        caplink(p,(4,)*s,base)
        for f in (2,3):
            full = comb(s+f-1,f)
            caplink(p,(f,)+(4,)*(s-1),base+(ge(row(p,f),full),))
        if s<2:
            continue
        full = comb(s+1,2)
        regular = pool.id()
        # At least two independent quadrics: either a regular pair, or
        # all share a linear factor. In the latter case the colon contains
        # as many independent linears as there are independent quadrics.
        guard = base+(ge(row(p,2),full-1),)
        caplink(p,(2,2)+(4,)*(s-2),guard+(-regular,))
        for t in range(2,full+1):
            g = base+(ge(row(p,2),full-t+1),regular)
            if t>s:
                add(*g)
                break
            c,d = ci((4,)*(s-1)),ci((4,)*(s-t))
            for k,r in enumerate(p):
                cap = (c[k] if k<len(c) else 0)+(d[k-1] if 1<=k<=len(d) else 0)
                add(*g,-ge(r,cap+1))

def le(p,q):
    for k,r in enumerate(p):
        for t,x in enumerate(r,1):
            add(-x,ge(row(q,k),t))

def exactsum(z,x,y):
    for a,b in product(range(len(x)+1),range(len(y)+1)):
        add(-ge(x,a),-ge(y,b),ge(z,a+b))
        add(ge(x,a+1),ge(y,b+1),-ge(z,a+b+1))

# Distinguish L, M and Q by bits 1,2,4. No symmetry assumption.
def weight(mask):
    return (mask&3).bit_count()+2*int(bool(mask&4))

E,dual = {},{}
for u,t in product(range(8),range(1,8)):
    if u&t:
        continue
    c = ci((weight(t),4,4,4))
    p = E[u,t] = [tuple(pool.id() for _ in range(cap)) for cap in c]
    for r in p:
        for x,y in zip(r,r[1:]):
            add(-y,x)
    v = dual[7^(u|t),t] = rev(p,c)
    for h in (p,v):
        gr(h)
        small_links(h)

# E[u,t] = S/((I:product(u)), product(t)). Dual intervals reverse the
# complementary colon sets, using the same three auxiliary quartics.
for family in (E,dual):
    for (u,t),p in family.items():
        parent = family[u,7^u]
        rest = 7^(u|t)
        if rest:
            child = family[u|t,rest]
            for k in range(len(parent)):
                exactsum(parent[k],row(p,k),row(child,k-weight(t)))
        for (v,w),q in family.items():
            if (u,t)!=(v,w) and u&v==u and t&w==w:
                le(q,p)

A = E[0,7]
for k in range(4):
    add(ge(A[k],comb(3+k,3)))
add(-ge(A[4],16))
clauses.extend(CardEnc.equals([x for r in A for x in r],101,
                              vpool=pool,encoding=EncType.cardnetwrk).clauses)
print("All divisor intervals, dual quotient comparisons and low-degree links:",
      pool.top,"variables,",len(clauses),"clauses",flush=True)
with Solver(name="cadical153",bootstrap_with=clauses) as sol:
    found = sol.solve()
    print("Feasible:",found,flush=True)
    if found:
        model = {x for x in sol.get_model() if x>0}
        def hf(p):
            return tuple(sum(x in model for x in r) for r in p)
        for (u,t),p in sorted(E.items()):
            h = hf(p)
            print("u,t",u,t,"length",sum(h),"h",h)
        assert sum(hf(A))==101 and hf(A)[:4]==(1,4,10,20) and hf(A)[4]<=15
```
