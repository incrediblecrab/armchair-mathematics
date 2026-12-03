```python
from itertools import combinations
from math import gcd, isqrt, prod
from collections import Counter
from sympy import factorint, primerange
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Can the *full* 14-index mask contain the verified 59-disk sextet
# without forcing 59 | q? Test both signs, with zero allowed in both.
def local(I,p):
    qr = {j*j % p for j in range(p)}
    signs = (qr, {0} | (set(range(p))-qr))
    return [(s,t) for s,C in enumerate(signs) for t in range(p)
            if all((t+i)%p in C for i in I)]

S = (33,39,48,54,55,56)
print("59-sextet, primes it forces by itself <=251:",
      [p for p in primerange(3,252) if not local(S,p)])
print("59-sextet, allowed (sign,translate) at 59:",local(S,59))

def copies(pattern):
    d0 = min(pattern)
    g = gcd(*(i-d0 for i in pattern))
    u = sorted((i-d0)//g for i in pattern)
    d = u[-1]
    return {tuple(b+h*i for i in v)
            for v in (u,sorted(d-i for i in u))
            for h in range(1,69//d+1) for b in range(70-h*d)}

bounds = [(4,3),(10,4),(15,5),(22,6),(26,7),(35,8),(40,9),(51,10),(52,11)]
windows = set()
for L,k in bounds:
    for h in range(1,69//k+1):
        for b in range(h):
            row = tuple(range(b,70,h))
            t = min(L,len(row))
            if t>k:
                windows.update((row[j:j+t],k) for j in range(len(row)-t+1))

# Selection preferences only: no 59-sextet copy itself is blacklisted.
other = [(0,1,8,11,19,23),(4,19,39,46,53,55),(0,1,15,38,52,53),
         (0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6),
         (0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),
         (0,1,2,9,11),(0,13,24,33,49)]
preferences = set().union(*(copies(P) for P in other))
pool = IDPool(start_from=71)
density = CardEnc.equals(lits=list(range(1,71)),bound=14,vpool=pool,
                         encoding=EncType.seqcounter).clauses
for row,k in sorted(windows):
    density.extend(CardEnc.atmost(lits=[i+1 for i in row],bound=k,vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
qr = {j*j%59 for j in range(59)}
classes = (qr, {0} | (set(range(59))-qr))
trials = []
for T in sorted(copies(S),key=lambda T:(T!=S,T)):
    for s,t in local(T,59):
        allowed = {i for i in range(70) if (i+t)%59 in classes[s]}
        trials.append((T,s,t,allowed))

def find_mask(extra):
    with Solver(name="cadical195",bootstrap_with=density) as sat:
        for row in sorted(extra):
            sat.add_clause([-i-1 for i in row])
        for j,(T,s,t,allowed) in enumerate(trials,1):
            assumptions = [i+1 for i in T]+[-i-1 for i in range(70) if i not in allowed]
            if sat.solve(assumptions=assumptions):
                model = set(sat.get_model())
                M = tuple(i for i in range(70) if i+1 in model)
                assert len(M)==14 and set(T)<=set(M)<=allowed and (s,t) in local(M,59)
                assert all(len(set(M).intersection(row))<=k for row,k in windows)
                assert not any(set(row)<=set(M) for row in extra)
                return j,(M,T,s,t)
    return len(trials),None

n,answer = find_mask(preferences)
print("copies/translate trials, trials used with preferences, witness:",len(trials),n,answer)
if answer is None:
    n,answer = find_mask(set())
    print("density-only trials used, witness:",n,answer)
if answer is not None:
    M,T,s,t = answer
    print("59 local witness residues:",[(i,(t+i)%59) for i in M])
    print("forced odd primes <=251:",[p for p in primerange(3,252) if not local(M,p)])
    pairs = set()
    for b,c,d,e in combinations(M,4):
        u,v,z = c-b,d-b,e-b
        a = ((u+v-z)**2-4*u*v)**2
        q = 8*(u+v-z)*(u-v-z)*(u-v+z)
        if q:
            g = prod(int(p)**(2*(int(k)//2)) for p,k in factorint(gcd(a,abs(q))).items())
            pairs.add((q//g,(a-b*q)//g))
    hist,best = Counter(),None
    for q,a in sorted(pairs):
        H = tuple((i,isqrt(a+i*q)) for i in M if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q)
        hist[len(H)] += 1
        if best is None or len(H)>len(best[2]):
            best = (q,a,H)
    print("common integer (q,a) tests, histogram, best:",len(pairs),sorted(hist.items()),best)
```
