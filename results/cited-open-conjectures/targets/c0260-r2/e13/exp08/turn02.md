```python
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

# Count the entire labeled (12 matched pairs, 2 exposed) search space,
# not just the equal-arm theta subfamily. Counts of degree sequences below
# are for specified labeled vertices; zeros can be discarded.
@cache
def simple(n1, n2, n3):
    ns = [0, n1, n2, n3]
    if (n1 + n3) % 2:
        return 0
    d = max((i for i in range(1, 4) if ns[i]), default=0)
    if not d:
        return 1
    ns[d] -= 1
    ans = 0
    for a in range(min(ns[1], d) + 1):
        for b in range(min(ns[2], d-a) + 1):
            c = d-a-b
            if c > ns[3]:
                continue
            ways = comb(ns[1], a)*comb(ns[2], b)*comb(ns[3], c)
            ans += ways*simple(ns[1]-a+b, ns[2]-b+c, ns[3]-c)
    return ans

def all_graphs(k, exposed):
    # From the simple-graph polynomial prod_{u<v}(1+x_u*x_v),
    # remove each forbidden pair factor by its formal inverse.
    ans = 0
    for a in range(k+1):         # fixed pairs contributing power 1
        for b in range(k-a+1):   # fixed pairs contributing power 2
            mult = (-1)**a * comb(k, a)*comb(k-a, b)
            for q in (range(4) if exposed else [0]):
                ns = [2*b, 2*a, 2*(k-a-b), 0]
                if exposed:
                    ns[3-q] += 2
                ans += mult * (-1)**q * simple(*ns[1:])
    return ans

T0 = [all_graphs(k, False) for k in range(13)]
T2 = [all_graphs(k, True) for k in range(13)]
C2 = []
for k in range(13):
    # No cubic component has odd order. Each structural pair stays
    # together, so both exposed vertices belong to the same component.
    C2.append(T2[k] - sum(comb(k,i)*C2[i]*T0[k-i] for i in range(k)))
    assert 0 <= C2[k] <= T2[k]

def brute(k):
    # Independent labeled neighbor-set enumeration for small parameters.
    n = 2*k+2
    adj = [set() for _ in range(n)]
    rem = [2]*(2*k)+[3,3]
    for v in range(0, 2*k, 2):
        adj[v].add(v+1)
        adj[v+1].add(v)
    def visit(u):
        if u == n:
            seen = {0}
            stack = [0]
            while stack:
                for v in adj[stack.pop()]-seen:
                    seen.add(v)
                    stack.append(v)
            return (1, int(len(seen)==n))
        choices = [v for v in range(u+1,n) if rem[v] and v not in adj[u]
                   and (u,v)!=(n-2,n-1)]
        total = conn = 0
        for vs in combinations(choices,rem[u]):
            for v in vs:
                adj[u].add(v); adj[v].add(u); rem[v] -= 1
            x,y = visit(u+1)
            total += x; conn += y
            for v in vs:
                adj[u].remove(v); adj[v].remove(u); rem[v] += 1
        return total,conn
    return visit(0)

for k in range(4):
    assert brute(k) == (T2[k], C2[k])
print("k : connected vertex-labeled graphs with prescribed structural pairs")
for k, n in enumerate(C2):
    print(k, n)
stub_multiplicity = 2**24 * factorial(3)**2
total = C2[12]*stub_multiplicity
print("k=12 all vertex-labeled graphs:", T2[12])
print("k=12 connected, incidence-labeled pairings:", total)

# Refine the previous universal witness cap using the paper's strong-color
# condition. Every cubic vertex has at least one strong color. Select one.
# Any compatible ordinary-color pair joins DIFFERENT selected strong
# colors. Thus its number of options is bounded by the perfect-matching
# count of a complete graph with four independent parts.
@cache
def multipartite(parts):
    if not sum(parts):
        return 1
    p = list(parts)
    p[-1] -= 1
    ans = 0
    for i in range(len(p)-1):
        if p[i]:
            ways = p[i]
            p[i] -= 1
            ans += ways*multipartite(tuple(sorted(p)))
            p[i] += 1
    return ans

@cache
def ordinary_cap(n):
    return max(multipartite((a,b,c,n-a-b-c))
               for a,b,c in combinations_with_replacement(range(n+1),3)
               if c <= n-a-b-c)

def strong_cap(n):
    return prod(range(1,n,2))

# An induced matching of m edges has 4m incidences going outside its
# endpoints, hence 4m <= 3(26-2m), or at most 14 endpoints per color.
# Each exposed vertex needs a strong free incidence; they cannot pair
# to one another, so there are at least four strong free incidences.
best = 0
profiles = []
for a,b in combinations_with_replacement(range(0,27,2),2):
    for strong in combinations_with_replacement(range(0,15,2),4):
        if a+b+sum(strong)!=54 or sum(strong)<4:
            continue
        z = ordinary_cap(a)*ordinary_cap(b)*prod(strong_cap(s) for s in strong)
        if z > best:
            best,profiles = z,[]
        if z == best:
            profiles.append(((a,b),strong))
print("max upper bound for one incidence witness:",best,"profiles:",profiles)
print("necessary witness clauses for the full labeled outer problem:",
      (total+best-1)//best)
print("upper bound on number covered by the first 512 witnesses:",
      294555228364800000 + 2*1261714251571200000 +
      2364743459635200000 + 508*best, "out of",total)
```
