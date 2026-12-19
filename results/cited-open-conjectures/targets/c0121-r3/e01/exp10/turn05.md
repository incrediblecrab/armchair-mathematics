```python
from collections import Counter
from functools import cache
from itertools import product
import sympy as sp

# Check a path-orientation explanation for the x6 midpoint inequality.
# First derive the three one-factor tables independently from Ptolemy.
x = sp.symbols("x1:7")
x1,x2,x3,x4,x5,x6 = x
B = sp.zeros(6)
for i,j in [(1,2),(2,3),(3,1),(3,4),(4,5),(5,3),(5,6)]:
    B[i-1,j-1], B[j-1,i-1] = 1,-1
y = [sp.prod(x[i]**(-B[i,j]) for i in range(6)) for j in range(5)]
p48 = (x3*x6+x4)/x5
p28 = (x1*p48+x2)/x3
p05 = (x3+x5)/x4
p25 = (x1+x2*p05)/x3
P = [(1+p28)/x1,(p28+p48)/x2,(1+p25)/x2]
def mask(*es):
    return sum(1<<(e-1) for e in es)
F = [(0,mask(1),mask(1,3),mask(1,3,5)),
     (0,mask(3),mask(2,3),mask(3,5),mask(2,3,5)),
     (0,mask(4),mask(3,4),mask(2,3,4))]
for states,shift,p in zip(F,(x1,x3,x4),P):
    assert sp.cancel(shift*p-sum(sp.prod(y[j] for j in range(5) if m>>j&1)
                                 for m in states))==0
assert B.det()==1 and -B*sp.Matrix([1,1,1,1,1,0])==sp.eye(6)[:,5]

# Tree edges 1,2 enter the middle edge 3; edges 4,5 leave it.
edge = {1:(0,2),2:(1,2),3:(2,3),4:(3,4),5:(3,5)}
paths = [(1,3,5),(2,3,5),(2,3,4)]
@cache
def components(k,lo,hi):
    segs = []
    run = []
    for e in (*paths[k],0):
        if e and (hi^lo)&mask(e):
            run.append(e)
        elif run:
            segs.append((edge[run[0]][0],edge[run[-1]][1],mask(*run)))
            run = []
    return tuple(segs)

# For EVERY pair of single-factor states, intersection and union fixed,
# prove by enumeration that the two states are assigned by independently
# choosing the owner of each entire directed path component.
for k,states in enumerate(F):
    for lo,hi in {(a&b,a|b) for a,b in product(states,repeat=2)}:
        segs = components(k,lo,hi)
        rebuilt = {(lo+sum(s[2] for bit,s in zip(bits,segs) if bit),
                    lo+sum(s[2] for bit,s in zip(bits,segs) if not bit))
                   for bits in product((0,1),repeat=len(segs))}
        assert rebuilt=={(a,b) for a,b in product(states,repeat=2)
                         if (a&b,a|b)==(lo,hi)}
print("Ptolemy, unit x6 step, and all single-factor path decompositions verified.")

# Nontrivial finite test: a=b=c=3, fixed Laurent exponents (-2,-2,-2,-1,-2).
# The three d-vectors are (q,q+1,q+2,q,q) at q=1,2,3.
kinds = (0,)*3+(1,)*3+(2,)*3
def pack(d):
    return sum(z<<(4*j) for j,z in enumerate(d))
weight = {m:pack([(m>>j)&1 for j in range(5)]) for states in F for m in states}
layer = {pack((q,q+1,q+2,q,q)):[] for q in (1,2,3)}
for states in product(*(F[k] for k in kinds)):
    d = sum(weight[m] for m in states)
    if d in layer:
        layer[d].append(sum(m<<(5*j) for j,m in enumerate(states)))
A,C,D = layer.values()
assert (len(A),len(C),len(D))==(378,810,78)
outer = Counter((s&t,s|t) for s in A for t in D)
middle = Counter()
for s in C:
    for t in C:
        key = s&t,s|t
        if key in outer:
            middle[key] += 1

@cache
def orientations(arcs,out):
    if not arcs:
        return int(not any(out))
    s,t = arcs[-1]
    return sum(orientations(arcs[:-1],out[:v]+(out[v]-1,)+out[v+1:])
               for v in (s,t) if out[v]>0)

div = [0]*6
for s,t in edge.values():
    div[s] -= 2
    div[t] += 2
graphs = set()
tight = 0
for (lo,hi),n in outer.items():
    arcs = tuple(sorted((s,t) for j,k in enumerate(kinds)
                        for s,t,_ in components(k,(lo>>(5*j))&31,(hi>>(5*j))&31)))
    graphs.add(arcs)
    deg = [sum(v in arc for arc in arcs) for v in range(6)]
    assert not any(d%2 for d in deg)
    euler = orientations(arcs,tuple(d//2 for d in deg))
    biased = orientations(arcs,tuple((d+v)//2 for d,v in zip(deg,div)))
    assert (biased,euler)==(n,middle[lo,hi]) and euler>=biased
    tight += euler==biased
print("Endpoint-pair classes, distinct endpoint multigraphs, equality classes:",
      len(outer),len(graphs),tight)
print("Outer pairs, midpoint pairs in same classes, all midpoint pairs:",
      sum(outer.values()),sum(middle.values()),len(C)**2)
```
