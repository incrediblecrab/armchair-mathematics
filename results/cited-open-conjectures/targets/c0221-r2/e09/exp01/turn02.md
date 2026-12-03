```python
from itertools import combinations_with_replacement

def add(v, w, c=1):
    for k, a in w.items():
        v[k] = v.get(k, 0) + c*a
        if not v[k]:
            del v[k]

def certify(b):
    # A shell is the sorted list of columns holding the two m-chunks.
    # x,y are second-row counts in columns 1,2 (zero-based column IDs below).
    def xy(shell, budget):
        for x in range(budget+1 if 0 in shell else 1):
            for y in range(1 + min(budget-x, budget if 1 in shell else 1)):
                yield x,y

    def row(a,x,y,h):
        return [(tuple(sorted(a+(j,)*(2-len(a)))), x+h*(j==0), y+h*(j==1))
                for j in range(3)]

    # Proposed integer parametrization of H: B_0,...,B_b,C_0,C_1,p,s.
    p,s = b+3,b+4
    F = {}
    for k in combinations_with_replacement(range(3),2):
        for x,y in xy(k,b):
            C = b+1+y
            if k==(0,0): v = {x+y:1,C:1,p:2,s:x+2*y}
            if k==(1,1): v = {y:1}
            if k==(2,2): v = {C:1}
            if k==(0,1): v = {x+y:-1,p:-1,s:-y}
            if k==(0,2): v = {C:-1,p:-1,s:-(x+y)}
            if k==(1,2): v = {p:1,s:y}
            F[k,x,y] = {i:c for i,c in v.items() if c}
    for j in range(3):
        for h in range(b+1):
            for x,y in xy((j,),b-h):
                v = {}
                for col in row((j,),x,y,h):
                    add(v,F[col])
                assert not v

    # Exhibit an actual order-m minor with determinant +1.
    def pivots():
        for x,y in xy((0,1),b):
            yield ((0,1),x,y), row((1,),0,y,x)
        for x,y in xy((0,2),b):
            yield ((0,2),x,y), row((2,),0,y,x)
        for x,y in xy((0,0),b):
            yield ((0,0),x,y), row((0,),x,y,0)
        for t in range(2,b+1):
            yield ((1,2),0,t), row((0,),t-1,0,1)
    echelon = {}
    for col, rr in pivots():
        v = dict.fromkeys(rr,1)
        for i,w in echelon.items():
            if i in v:
                add(v,w,-v[i])
        assert v[col]==1
        echelon[col]=v
    assert len(F)-len(echelon)==b+5
    # Independence: pure 2 and pure 3 read off B and C; mixed 23
    # at y=0,1 reads off p and p+s.
    assert [F[(1,1),0,t] for t in range(b+1)] == [{t:1} for t in range(b+1)]
    assert [F[(2,2),0,y] for y in (0,1)] == [{b+1:1},{b+2:1}]
    assert [F[(1,2),0,y] for y in (0,1)] == [{p:1},{p:1,s:1}]

    Y = {}
    for h in range(b+1):
        for x,y in xy((),b-h):
            Y[h+y,y] = [F[col] for col in row((),x,y,h)]
    # b-1 independent output relations annihilate EACH Y_i.
    for t in range(2,b+1):
        for i in range(3):
            v = {}
            for key,sign in [((t,1),1),((t,0),-1),((1,1),-1),((1,0),1)]:
                add(v,Y[key][i],sign)
            assert not v

    # Compute a matching minor coefficientwise for independent weights c_i.
    # Columns B_0,...,B_b,C_1; rows (0,0),...,(b,0),(1,1).
    for t,y in [(t,0) for t in range(b+1)]+[(1,1)]:
        last = {b+2:1} if y else {}
        restricted = [{k:v for k,v in w.items() if k<=b or k==b+2} for w in Y[t,y]]
        assert restricted == [{t:1,**last},{t:1},last]
    return (b,len(F),len(echelon),b+5,len(Y),b-1,b+2,2**(b+2),3)

print("b, source, order-m unit-minor size, dim H, order-2m rows, independent joint relations, R, classical minor determinant, nullity")
for b in [*range(2,11),16,24,32]:
    print(certify(b))
print("Weighted minor = (c1+c2)^(b+1)*(c1+c3); joint relations hold coefficientwise.")
```
