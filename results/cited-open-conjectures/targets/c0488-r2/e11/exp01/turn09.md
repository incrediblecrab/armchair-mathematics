```python
from math import comb
from functools import cache
from itertools import product
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Produce and independently check an UNSAT proof for the two opposite orders.
@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k+1-d):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def bound(i,a):
    if i == 0:
        return 4 if a else 0
    n, b = a, 0
    for j in range(i,0,-1):
        if not n:
            break
        k = j
        while comb(k+1,j) <= n:
            k += 1
        n -= comb(k,j)
        b += comb(k+1,j+1)
    return b-int(i>=3 and a>0)

P = IDPool()
T = P.id()
F = [[T]]
def clause(*xs):
    s = set(xs)
    if T not in s and not any(-x in s for x in s):
        F.append(sorted(s-{-T}))

def row(p,i):
    return p[i] if 0<=i<len(p) else ()

def ge(r,v):
    return T if v<=0 else r[v-1] if v<=len(r) else -T

def growth(p,guard=()):
    for i,(r,s) in enumerate(zip(p,p[1:])):
        for a in range(len(r)+1):
            clause(*guard,ge(r,a+1),-ge(s,bound(i,a)+1))

def reflect(p,c):
    return [tuple(-ge(row(p,k),a) for a in range(cap,0,-1))
            for k,cap in reversed(tuple(enumerate(c)))]

def wt(u):
    return (u&3).bit_count()+2*int(bool(u&4))

E, splits = {},set()
for order in ((1,2,4),(4,2,1)):
    for i in range(3):
        u = sum(order[:i])
        for j in range(i+1,4):
            t = sum(order[i:j])
            if (u,t) not in E:
                c = ci((wt(t),4,4,4))
                p = E[u,t] = [tuple(P.id() for _ in range(cap)) for cap in c]
                for r in p:
                    for x,y in zip(r,r[1:]):
                        clause(-y,x)
                v = reflect(p,c)
                growth(p)
                growth(v)
                for s in range(1,len(v[1])+1):
                    for d in (2,3):
                        g = (-ge(v[1],s),ge(v[1],s+1),ge(v[d],comb(s+d-1,d)))
                        b = ci((d,)+(4,)*(s-1))
                        for k,r in enumerate(v):
                            clause(*g,-ge(r,(b[k] if k<len(b) else 0)+1))
                        growth(reflect(v,b),g)
            for k in range(i+1,j):
                splits.add((u,sum(order[i:k]),sum(order[k:j])))
for u,t,w in sorted(splits):
    z,p,q = E[u,t|w],E[u,t],E[u|t,w]
    for k,r in enumerate(z):
        a,b = row(p,k),row(q,k-wt(t))
        for i,j in product(range(len(a)+1),range(len(b)+1)):
            clause(-ge(a,i),-ge(b,j),ge(r,i+j))
            clause(ge(a,i+1),ge(b,j+1),-ge(r,i+j+1))
for (u,t),p in E.items():
    for (v,w),q in E.items():
        if (v,w)!=(u,t) and (u&v)==u and (t&w)==w:
            for k,r in enumerate(q):
                for i,x in enumerate(r,1):
                    clause(-x,ge(row(p,k),i))

A = E[0,7]
for k in range(4):
    clause(ge(A[k],comb(k+3,3)))
clause(-ge(A[4],16))
bits = [x for r in A[4:] for x in r]
F.extend(CardEnc.atmost([-x for x in bits],len(bits)-(101-35),
                        vpool=P,encoding=EncType.cardnetwrk).clauses)
print("Threshold CNF for length >= 101:",P.top,"variables,",len(F),"clauses",flush=True)
with Glucose4(bootstrap_with=F,with_proof=True) as prover:
    assert not prover.solve()
    proof = prover.get_proof()
print("Proof lines:",len(proof),flush=True)

# A RUP addition C is valid iff unit propagation on the current clauses
# and all negated literals of C yields conflict. Keeping deleted clauses
# is sound. The verifier never calls solve(), only propagation.
added = 0
empty = False
with Minisat22(bootstrap_with=F) as checker:
    for line in proof:
        if line.startswith("d"):
            continue
        vals = list(map(int,line.split()))
        assert vals[-1]==0
        c = vals[:-1]
        ok,_ = checker.propagate(assumptions=[-x for x in c])
        assert not ok, ("non-RUP addition",added,c)
        checker.add_clause(c)
        added += 1
        if not c:
            empty = True
            break
assert empty
print("Independently verified RUP additions through the empty clause:",added)
print("Proof SHA256:",sha256(("\n".join(proof)+"\n").encode()).hexdigest())
```
