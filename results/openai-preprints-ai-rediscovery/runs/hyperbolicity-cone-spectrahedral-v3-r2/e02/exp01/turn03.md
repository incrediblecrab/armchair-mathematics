```python
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction as Q

J = range(6)
sets = lambda k: list(map(frozenset, combinations(J,k)))
A,B,C = (frozenset((i,i+1)) for i in (0,2,4))
T = sets(3)
D = set(sets(2)) - {A,B}
F = set(sets(4)) - {A|B,A|C,B|C}
key = lambda s,t: tuple(int(i in s)+int(i in t) for i in J)
delta = Counter(key(s,t) for s in T for t in T)
delta.subtract(key(s,t) for s in D for t in F)
par = list(range(20))
def root(i):
    while par[i]!=i:
        i=par[i]
    return i
joins = []
for i,j in combinations(range(20),2):
    if len(T[i]&T[j])==2 and delta[key(T[i],T[j])]==2 and root(i)!=root(j):
        par[root(i)]=root(j)
        joins.append((i,j))
label = lambda s: ''.join(str(i+1) for i in sorted(s))
print("forced equalities spanning the classes:", [(label(T[i]),label(T[j])) for i,j in joins])

# Identify off-diagonal entries under the pair flips and A/B swap.
cube = lambda s: tuple(int(2*i+1 in s) for i in range(3)) if all(s&p for p in (A,B,C)) else None
def var(s,t):
    v,w = cube(s),cube(t)
    if v==w: return "one"
    if v is None or w is None: return "q"
    d = tuple(x^y for x,y in zip(v,w))
    return str((d[0]+d[1],d[2]))
lhs=defaultdict(Counter)
for s in T:
    for t in T:
        lhs[key(s,t)][var(s,t)]+=1
rows={}
for k,m in lhs.items():
    c=dict(m)
    rhs=delta[k]-c.pop("one",0)
    if c or rhs:
        rows.setdefault((tuple(sorted(c.items())),rhs),k)
def display(row):
    c,r=row
    return (''.join(map(str,rows[row])),dict(c),r)

# Find a smallest inconsistent subsystem of orbit-averaged coefficient equations.
def inconsistent(sub):
    piv={}
    for c,r in sub:
        a={v:Q(n) for v,n in c}
        b=Q(r)
        while a:
            v=min(a)
            if v not in piv:
                d=a[v]
                piv[v]=({i:n/d for i,n in a.items()}, b/d)
                break
            p,t=piv[v]
            d=a[v]
            b-=d*t
            for i,n in p.items():
                a[i]=a.get(i,0)-d*n
                if not a[i]: del a[i]
        else:
            if b: return True
    return False
for size in range(1,len(rows)+1):
    witness=next((sub for sub in combinations(rows,size) if inconsistent(sub)),None)
    if witness:
        print("inconsistent coefficient equations (exponent, LHS after removing unit entries, RHS):")
        for r in witness: print(display(r))
        break
```
