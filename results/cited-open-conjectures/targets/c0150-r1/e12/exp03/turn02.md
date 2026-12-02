```python
from itertools import combinations
from math import comb, prod
from fractions import Fraction

# A four-edge subset is encoded by the six adjacency bits of its line graph.
pairs = list(combinations(range(4), 2))
def statistics(mask):
    a = [[0] * 4 for _ in range(4)]
    for k, (i, j) in enumerate(pairs):
        a[i][j] = a[j][i] = (mask >> k) & 1
    remaining = set(range(4))
    divisor = 1
    while remaining:
        stack = [remaining.pop()]
        size = 0
        while stack:
            i = stack.pop()
            size += 1
            for j in range(4):
                if a[i][j] and j in remaining:
                    remaining.remove(j)
                    stack.append(j)
        divisor *= size + 1
    p3 = sum(a[i][j] + a[j][k] + a[k][i] == 2
             for i, j, k in combinations(range(4), 3))
    match2 = a[0][1]*a[2][3] + a[0][2]*a[1][3] + a[0][3]*a[1][2]
    base = 45 + 15*mask.bit_count() + 15*p3 + 5*match2
    return 720 // divisor, base

stats = [statistics(i) for i in range(64)]
def mask4(a, b, c, d):
    es = (a, b, c, d)
    return sum(bool(es[i] & es[j]) << k for k, (i, j) in enumerate(pairs))

def edge(u, v):
    return (1 << u) | (1 << v)

types = {
    "four independent edges": [(0,1),(2,3),(4,5),(6,7)],
    "wedge + two edges": [(0,1),(1,2),(3,4),(5,6)],
    "two wedges": [(0,1),(1,2),(3,4),(4,5)],
    "3-star + edge": [(0,1),(0,2),(0,3),(4,5)],
    "3-path + edge": [(0,1),(1,2),(2,3),(4,5)],
    "4-star": [(0,1),(0,2),(0,3),(0,4)],
    "fork": [(0,1),(0,2),(0,3),(3,4)],
    "4-path": [(0,1),(1,2),(2,3),(3,4)],
}
print("Four-edge shape: 720/product(component orders), residual after base")
for name, es in types.items():
    weight, base = stats[mask4(*(edge(i,j) for i,j in es))]
    print(name, weight, weight-base)

# Global base: J adjacent edge pairs, H three-edge paths, K three-edge stars.
# Two disjoint line-graph edges can be chosen in binom(J,2) - H - 3K ways.
def global_base(m, J, H, K):
    return 45*comb(m,4) + 15*comb(m-2,2)*J + 15*(m-3)*H + 5*(comb(J,2)-H-3*K)

profiles = [(3,6,7,10), (4,4,9,9)]
def common_statistics(d, n):
    L = 2 + sum(x-2 for x in d)
    J = n-L-len(d) + sum(comb(x,2) for x in d)
    H = n-1-L + sum(x*(x-2) for x in d)
    K = sum(comb(x,3) for x in d)
    star = sum(comb(x,4) for x in d)
    fork = sum(x*comb(x-1,2) for x in d)
    return J, H, K, star, fork

print("n, residues of 720 times fourth layer modulo 19 (A, B)")
for n in range(47,57):
    residues = []
    for d in profiles:
        J,H,K,star,fork = common_statistics(d,n)
        residues.append((global_base(n-1,J,H,K)-6*star+4*fork) % 19)
    assert (residues[0] - residues[1]) % 19 == 2
    print(n, *residues)

# Independent direct sum over every four-edge subset for a reproducible pair:
# degrees in listed order along a path; every hub link and pendant has length 2.
def direct(d):
    es = []
    fresh = 4
    for i in range(3):
        es.extend([edge(i,fresh), edge(fresh,i+1)])
        fresh += 1
    for i,x in enumerate(d):
        for _ in range(x - (1 if i in (0,3) else 2)):
            es.extend([edge(i,fresh), edge(fresh,fresh+1)])
            fresh += 2
    assert fresh == 47 and len(es) == 46
    return sum(stats[mask4(*s)][0] for s in combinations(es,4))

a,b = map(direct,profiles)
print("Direct example: 720 Q4(A), 720 Q4(B), Q4(A)-Q4(B):", a,b,Fraction(a-b,720))
```
