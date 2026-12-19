```python
from collections import Counter
from fractions import Fraction as F

# Aggregate only completed fixed-root runs; do not double count prism or
# alternate-root tests. The copy column is a reduction, not an LP result.
columns = tuple(map(F, ("1/4","3/8","7/16","15/32","1/2","9/16","7/12","5/8")))
rows = {
    # d: (all reduced classes, copy classes, non-copy optimum histogram)
    1: (791586,335070,(255403,0,0,0,143289,2,0,57822)),
    3: (57012377,42031881,(6511998,96,578,1,6092304,82,67,2375370)),
    5: (402578737,327476570,(29101290,1072,4331,0,33082421,739,111,12912203)),
    7: (270879196,210254348,(20993558,155,3680,0,28076855,539,16,11550045)),
    9: (7604433,3967406,(1015294,0,0,0,1706253,0,0,915480)),
    11: (0,0,(0,)*8),
    13: (0,0,(0,)*8),
}
for d,(total,copy,h) in rows.items():
    assert total == copy + sum(h), (d,total,copy,h)
totals = tuple(sum(row[2][i] for row in rows.values()) for i in range(8))
print("Reduced classes:",sum(row[0] for row in rows.values()),
      "copy reductions:",sum(row[1] for row in rows.values()),
      "exact non-copy optima:",sum(totals))
print("Combined non-copy histogram:",dict(zip(map(str,columns),totals)))
print("Number below 1/8:",sum(h for p,h in zip(columns,totals) if p<F(1,8)))

# Give a short, independently checkable witness for sharpness of the
# observed minimum. G is the 13-prism with only rung 0 subdivided at x=26.
# Indices: a_i=i, b_i=13+i. The core is the ladder on columns 1,...,12.
n=27
full=(1<<n)-1
g=[0]*n
def edge(i,j):
    assert i!=j and not(g[i]>>j&1)
    g[i]|=1<<j
    g[j]|=1<<i
for i in range(13):
    edge(i,(i+1)%13)
    edge(13+i,13+(i+1)%13)
    if i: edge(i,13+i)
edge(0,26)
edge(13,26)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def independent(g,s):
    return not any(g[v]&s for v in bits(s))
assert [i for i in range(n) if g[i].bit_count()!=3]==[26]
assert all(not(g[i]&g[j]) for i in range(n) for j in bits(g[i]))
x,u,v=26,0,13
C=full&~((1<<x)|g[x])
U,V=g[u]&C,g[v]&C
assert not U&V and C.bit_count()==24

# Pull a distribution back from C5. The walk starts and ends at 0, so
# both U vertices map to 0 and both V vertices map to 1.
walk=(0,1,2,3,4,0,1,0,1,0,1,0)
phi={i+13*b:(t+b)%5 for i,t in enumerate(walk,1) for b in (0,1)}
assert set(phi)==set(bits(C))
assert all((phi[i]-phi[j])%5 in (1,4) for i in phi for j in bits(g[i]&C))
assert {phi[i] for i in bits(U)}=={0} and {phi[i] for i in bits(V)}=={1}
dist=Counter({0:1})
for j in range(5):
    dist[sum(1<<i for i in phi if phi[i] in (j,(j+2)%5))]+=3
assert sum(dist.values())==16 and all(independent(g,s) for s in dist)
marg=[sum(t for s,t in dist.items() if s>>i&1) for i in bits(C)]
A=sum(t for s,t in dist.items() if not s&U)
B=sum(t for s,t in dist.items() if not s&V)
J=sum(t for s,t in dist.items() if not s&(U|V))
assert set(marg)=={6} and (A,B,J)==(10,10,4)
# a_1 and b_1 are adjacent and marked, so their two inclusion events
# are disjoint, and neither can occur on A intersect B.
assert U>>1&1 and V>>14&1 and g[1]>>14&1
assert F(J,16)==1-2*F(3,8)
print("Sharp 13-prism witness: T=16, all core coverages=6,",
      "(A,B,joint) counts =", (A,B,J), "exact optimum =", F(J,16))

# Actually extend the certificate to independent sets of the full graph.
atoms=[s for s,t in dist.items() for _ in range(t)]
both=[i for i,s in enumerate(atoms) if not s&(U|V)]
umass=both+[i for i,s in enumerate(atoms) if not s&U and s&V][:6-len(both)]
vmass=both+[i for i,s in enumerate(atoms) if not s&V and s&U][:6-len(both)]
for i in range(16):
    if i in umass: atoms[i]|=1<<u
    if i in vmass: atoms[i]|=1<<v
    if i not in umass and i not in vmass: atoms[i]|=1<<x
assert all(independent(g,s) for s in atoms)
covers=tuple(sum(s>>i&1 for s in atoms) for i in range(n))
assert min(covers)>=6
print("Full graph certificate: (mask,multiplicity) =",
      [(hex(s),t) for s,t in sorted(Counter(atoms).items())],
      "minimum coverage =",min(covers),"/ 16")

# Independent audit of the rarest reported value (15/32, one graph):
# check the printed primal atoms and dual bound against EVERY independent
# set of its core, without an LP, a solver, or maximal-column reduction.
g=[65570,769,1048712,8212,131144,33554497,4194352,67109124,
   524418,16779266,16826368,528896,1058816,20488,140288,328704,
   8421377,278544,4358144,2099456,2101252,68681728,8650816,
   37814272,1536,8388640,2097280]
x=24
u,v=bits(g[x])
C=full&~(1<<x|g[x])
U,V=g[u]&C,g[v]&C
atoms=[(5972128,3),(6492456,1),(9488554,1),(10231953,1),
       (10621257,2),(10752308,1),(34949322,2),(35918025,1),
       (35918101,1),(35987732,1),(35997898,3),(39518344,1),
       (39897365,1),(40019974,1),(71880758,3),(71901236,1),
       (76075062,2),(76288073,1),(76720449,3),(76816657,1),(105031941,1)]
dual=[1,2,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1]
assert all(not s&~C and independent(g,s) and t>0 for s,t in atoms)
assert sum(t for s,t in atoms)==32
cov=[sum(t for s,t in atoms if s>>i&1) for i in bits(C)]
av=[sum(t for s,t in atoms if not s&z) for z in (U,V,U|V)]
assert min(cov+av[:2])>=12 and av[2]==15
w=dict(zip(bits(C),dual,strict=True))
def prices(p,s,t):
    if not p:
        yield t+4*(not s&(U|V))
        return
    b=p&-p
    i=b.bit_length()-1
    yield from prices(p^b,s,t)
    yield from prices(p&~(b|g[i]),s|b,t+w[i])
enum=Counter(prices(C,0,0))
upper=(F(max(enum))-F(3,8)*sum(dual))/4
assert upper==F(15,32)
print("15/32 witness independently audited:",
      sum(enum.values()),"independent core sets; primal availability counts",av,
      "dual weight sum",sum(dual),"max integer price",max(enum),
      "exact upper = lower =",upper)
```
