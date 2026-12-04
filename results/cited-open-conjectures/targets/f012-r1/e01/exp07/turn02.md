```python
from itertools import accumulate
from math import prod

# Low degrees: one repeated factor in the link of the diagonal chain
# of the five simplex blocks. It is the staircase fan of [0,1]^5
# modulo its two diagonal rays. Compute its invariant dimensions.
types = [((1,1,1,1,1),1), ((2,1,1,1),10), ((2,2,1),15),
         ((3,1,1),20), ((3,2),20), ((4,1),30), ((5,),24)]

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

S = [0]*7
for cyc,size in types:
    for rev in (0,1):
        D = [1,-1]
        for l in cyc:
            D = mul(D,[1]+[0]*(l-1)+[-(-1)**(rev*l)])
        L = [prod((k+1 if not rev or l%2==0 else int(k%2==0))
                  for l in cyc) for k in range(7)]
        h = [sum(D[i]*L[m-i] for i in range(m+1)) for m in range(7)]
        for m,v in enumerate(h):
            S[m] += size*v
        if not rev and len(cyc)==5:
            print("diagonal-link factor: identity",h)
assert all(x%240==0 for x in S)
inv = [x//240 for x in S]
print("diagonal-link factor: S5 x reversal invariants",inv)
assert all(x>0 for x in inv[:5]) and inv[5:]==[0,0]

# High degrees: build a free-orbit box point in a cone meeting the
# interior, without listing staircase paths. All lengths are in thirds.
for q in (6,12,18,24,30,36,60,120):
    p = q//3
    k = 2*p
    N = 5*q
    blocks = [[1+3*p*int(i==b) for i in range(q)] for b in range(4)]
    blocks.append([2]*q)
    plane = [3,0,3*(k-3),0,6]  # (u0,2v0) at height k
    assert (4*1+2)%3==0 and 1+2<k
    assert len(set(map(tuple,blocks)))==5
    cuts = {0,3*k}
    for lengths in [plane]+blocks:
        assert sum(lengths)==3*k
        cuts.update(accumulate(lengths))
    cuts = sorted(cuts)
    gaps = [b-a for a,b in zip(cuts,cuts[1:])]
    assert set(gaps) <= {1,2}
    f = len(gaps)
    s = f-k                       # height of the complementary box point
    assert sum(3-g for g in gaps)==3*s
    # Unequal numbers of face vertices projecting to u0 and v0
    # rule out even setwise stabilization of this face by a swap.
    u = sum(b<=3 for b in cuts[1:])
    v = sum(a>=3*(k-2) for a in cuts[:-1])
    assert u<=3<v
    low_end = 4*(q-1)
    high_end = s+N-f
    assert s<=2*k<=low_end and high_end==N-2*p
    print(f"q={q}: face rays={f}, u0/v0 fibers={u}/{v}, "
          f"diagonal-link interval=[0,{low_end}], "
          f"free-box interval=[{s},{high_end}], top={N-2*p}")
```
