```python
from functools import lru_cache
from itertools import combinations
from math import gcd
from collections import Counter
from pysat.solvers import Solver

# Compute the exact pair-compatibility graph. For a pair a,b, divide by
# h=gcd(128,a,b) and restrict to the densest coset mod h. Conversely,
# a successful local mask can be copied into every coset and thinned.
# In the local problem at least one of a/h,b/h is odd: normalize it to 1.
def eligible(m):
    return [k for k in range(1, m//2) if m//gcd(m,k) >= 32]

@lru_cache(None)
def profile(m, p):
    if 3*p > 2*m:
        return None
    K = eligible(m)
    T = {k:m+k for k in K}
    J = list(range(1,m+1))
    cnf = [[T[1]]]
    for k in K:
        for i in range(m):
            cnf.append([-T[k],-J[i],-J[(i+k)%m],-J[(i+2*k)%m]])

    # An exact-p mask can be rotated so every prefix of length l has
    # at least ceil(lp/m) points (start at a minimum discrepancy).
    # In disjoint triples the capacity is 2; in leftover singles it is 1.
    n, rem = divmod(m,3)
    cap = 2*n+rem-p
    top = 2*m
    def fresh():
        nonlocal top
        top += 1
        return top
    prev = []
    def add_loss(lit, limit):
        nonlocal prev
        cur = [fresh() for _ in range(cap+1)]
        cnf.append([-lit,cur[0]])
        for i,v in enumerate(prev):
            cnf.append([-v,cur[i]])
            if i<cap:
                cnf.append([-v,-lit,cur[i+1]])
        cnf.append([-cur[min(cap,limit)]])
        prev = cur
    cnf += [[J[0]],[J[1]]]
    for i in range(n):
        tri = J[3*i:3*i+3]
        one,two = fresh(),fresh()
        for a,b in combinations(tri,2):
            cnf.append([a,b,one])
        cnf.append(tri+[two])
        limit = ((2*m-3*p)*(i+1))//m
        add_loss(one,limit)
        add_loss(two,limit)
    for x in J[3*n:]:
        add_loss(-x,cap)

    good = set()
    with Solver(name='g4', bootstrap_with=cnf) as sat:
        for k in K:
            if sat.solve(assumptions=[T[k]]):
                model = set(sat.get_model())
                X = {i for i in range(m) if J[i] in model}
                assert len(X)>=p
                for d in (1,k):
                    assert not any((i+d)%m in X and (i+2*d)%m in X for i in X)
                good.add(k)
    assert 1 in good
    print("local modulus, weight, compatible unsigned partners of 1:",
          m,p,sorted(good-{1}),flush=True)
    return good

def compatible(a,b,o):
    h = gcd(128,gcd(a,b))
    m = 128//h
    a,b = a//h,b//h
    if a%2==0:
        a,b = b,a
    k = (pow(a,-1,m)*b)%m
    partners = profile(m,(o+h-1)//h)
    return partners is not None and min(k,m-k) in partners

for o in (85,84,83,82,81):
    K = [a for a in eligible(128) if compatible(a,a,o)]
    adj = {a:0 for a in K}
    for a,b in combinations(K,2):
        if compatible(a,b,o):
            adj[a] |= 1<<b
            adj[b] |= 1<<a
    required = (161-o-62+1)//2
    print("o, required unsigned steps, pair-graph edges:",o,required,
          sum(x.bit_count() for x in adj.values())//2,flush=True)
    for base in (1,2,4):
        # Exhaust all cliques containing the normalized minimum-valuation
        # step. Pairwise compatibility is necessary, not generally sufficient.
        counts = Counter()
        best = ()
        def visit(S,P):
            global best
            counts[len(S)] += 1
            if len(S)>len(best):
                best = S
            while P:
                bit = P & -P
                P ^= bit
                k = bit.bit_length()-1
                visit(S+(k,),P & adj[k])
        if base in adj:
            visit((base,),adj[base] & sum(1<<k for k in K if k%base==0))
        print("  base",base,"clique counts by size",sorted(counts.items()),
              "one largest clique",best,flush=True)
```
