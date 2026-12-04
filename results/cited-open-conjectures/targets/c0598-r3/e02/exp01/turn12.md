```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def bitmap(it):
    return sum(1 << i for i in it)

# Independent enumeration of anchor incidence multiplicities. A symbol
# is private or shared by one nonconsecutive pair. Remove one mandatory
# shared symbol on each diagonal and classify the remaining allocations.
diags = [(i, (i+2)%5) for i in range(5)]
multiplicities = []
for m in product(range(1,4), repeat=5):
    private = tuple(3-sum(v for e,v in zip(diags,m) if i in e) for i in range(5))
    if min(private) >= 0:
        multiplicities.append((m,private))
classes = {}
for m,private in multiplicities:
    key = min(tuple(m[(s+e*i)%5] for i in range(5)) for s in range(5) for e in (-1,1))
    classes.setdefault(key, []).append((m,private))
for key,L in sorted(classes.items()):
    m,private=L[0]
    d=sum(m)+sum(private)
    optional=tuple(sum(comb(d,k) for k in range(4) if 3-k<=p and (k or p<7))-5
                   for p in (0,1,2,3,7))
    print("double intersections, labelled patterns, ground size, optional trace bits at p=0,1,2,3..6,7..14:",
          sum(x-1 for x in m),len(L),d,optional)

patterns = ((1,3,5),(1,3,6),(1,4,6),(2,4,6),(2,4),(2,5),(3,5))
P = [bitmap(j for j,z in enumerate(patterns) if i in z) for i in range(1,7)]
assert len(set(P))==6 and all(x.bit_count()==3 for x in P)
assert all((not P[i]&P[j])==(j==i+1) for i,j in combinations(range(6),2))
print("empty-trace P6 on seven anonymous symbols, vertex masks:",P)

# Independent concrete (not orbit-quotiented) two-cop retrograde on the
# sharp control. Compare the entire winning region to a simple predicate.
fixed=[41,82,133,266,532,13,88,176,162]
base=fixed+[6|(1<<10)]
def closed(V):
    return [bitmap(j for j,y in enumerate(V) if j==i or not x&y) for i,x in enumerate(V)]
B=closed(base)
for p in range(1,15):
    V=fixed+[6|(1<<(10+j)) for j in range(p)]
    N=closed(V)
    n=len(V); U=(1<<n)-1
    C=list(combinations_with_replacement(range(n),2))
    E={q:{tuple(sorted((a,b))) for a in bits(N[q[0]]) for b in bits(N[q[1]])} for q in C}
    R={q:U&~(N[q[0]]|N[q[1]]) for q in C}
    while True:
        reply={}
        for q,S in R.items():
            reply[q]=bitmap(r for r in range(n) if N[r]&S)
        D=R.copy()
        for q in C:
            for z in E[q]: D[q]&=reply[z]
        if D==R: break
        R=D
    proj=lambda i:min(i,9)
    for (a,b),safe in R.items():
        assert safe==bitmap(r for r in range(n) if
                            not ((B[proj(a)]|B[proj(b)])>>proj(r)&1))
        assert safe
    guards=next(q for q in combinations(range(9),3) if N[q[0]]|N[q[1]]|N[q[2]]==U)
    if p in (1,14):
        print("p,order,initial cop pairs,closed evading states,min/max starts,dominating ground masks:",
              p,n,len(C),sum(s.bit_count() for s in R.values()),
              (min(s.bit_count() for s in R.values()),max(s.bit_count() for s in R.values())),
              [V[i] for i in guards])
print("exact two-cop trap equals the inverse image of the Petersen distance>=2 predicate at all 14 pool sizes")
```
