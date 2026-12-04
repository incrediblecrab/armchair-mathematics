```python
from itertools import product

C = range(4)
# Roles I,Q,Y,Z: repeat I->Q->I (AB), then I->Y->Z->I (ABA).
# Each pair below is (inner-cycle color, v color). These templates are
# tested against both rail diagonals, not a union of their relations.
inner = {
    0: ((0,3),(2,3),(1,3),(2,1)),
    1: ((1,3),(0,3),(2,1),(0,2)),
}
steps = ((0,1,0),(1,0,1),(0,2,0),(2,3,1),(3,0,0))
def rail(p,q,a,b,odd):
    return not ({p,q} & {a,b}) and (p == q or (a != b) == bool(odd))

for parity, template in inner.items():
    for src,dst,flip in steps:
        u,v = template[src]
        w,x = template[dst]
        assert u != w and len({u,w,v}) == 3
        assert rail(0,w,v,x,parity^flip) and rail(v,x,0,w,parity^flip)
    print("verified inner template, m parity",parity,template)

# In both templates u_Q=u_Z, and u_I,u_Y,u_Z are distinct. Rename
# those three colors to 0,1,2 for the outer calculation only.
F = {}
for apex in C:
    f = {(a,b,a,b) for a,b in product(C,repeat=2)}
    for d in range(1,7):
        F[apex,d] = f
        f = {(a,b,y,z) for a,b,x,y in f for z in C if len({x,apex,z}) == 3}
    assert F[apex,5] == F[apex,6]

O = list(product(C,repeat=3))  # b,L,R
def relation(u,w,d):
    return [{j for j,(c,M,N) in enumerate(O)
             if len({u,w,L,R}) >= 3 and (b,R,M,c) in F[w,d]}
            for b,L,R in O]

pivots = {}
examples = {}
for s,t in product(range(1,6),repeat=2):
    IQ,QI,IY,YZ,ZI = [relation(u,w,d) for u,w,d in
                        [(0,2,s),(2,0,t),(0,1,s),(1,2,t),(2,0,s)]]
    pivots[s,t] = set()
    for i in range(len(O)):
        q = next((q for q in sorted(IQ[i]) if i in QI[q]), None)
        if q is None:
            continue
        yz = next(((y,z) for y in sorted(IY[i]) for z in sorted(YZ[y]) if i in ZI[z]), None)
        if yz is not None:
            pivots[s,t].add(i)
            examples[s,t,i] = tuple(O[h] for h in (i,q,*yz))
print("pivot counts; rows s=1..5, columns t=1..5")
for s in range(1,6):
    print([len(pivots[s,t]) for t in range(1,6)])
common = set.intersection(*pivots.values())
print("outer pivots working for EVERY length pair:",[O[i] for i in sorted(common)])
print("failures:",[st for st,p in pivots.items() if not p])
for s,t in ((1,1),(1,2),(2,1),(2,2),(5,5)):
    p = common or pivots[s,t]
    if p:
        print((s,t),"outer I,Q,Y,Z:",examples[s,t,min(p)])
```
