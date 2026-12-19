```python
from itertools import product

C = range(4)
# Explicit spoke layout: inner cycle u_i; v_i lies in the hub,u_i,u_{i+1}
# sector. The spoke quadrilateral is (hub,v_i,u_{i+1},v_{i+1}) in cyclic
# order. Guard the remaining triangle (u_i,u_{i+1},v_i). Outside, b_i
# meets u_i,u_{i+1}; the b_i--b_{i+1} path is fanned at u_{i+1}.
# Check both choices of rail diagonal, without conflating their odd relations.

fan = {}
for apex in C:
    F = {(a,b,a,b) for a,b in product(C,repeat=2)}
    for d in range(1,7):
        fan[apex,d] = F
        F = {(a,b,y,z) for a,b,x,y in F for z in C
             if len({x,apex,z}) == 3}
    assert fan[apex,5] == fan[apex,6]

S = [(u,v,b,L,R) for u,v,b,L,R in product(C,repeat=5)
     if v != 0 and v != u]
n = len(S)

def rails(p,q,a,b,j):
    return not ({p,q} & {a,b}) and (p == q or ((a == b) == (j%2 == 0)))

def tables(spoke_poles):
    T = {(j,d): ([0]*n,[0]*n) for j in (2,3) for d in range(1,6)}
    bits = [1<<i for i in range(n)]
    for i,(u,v,b,L,R) in enumerate(S):
        for h,(w,x,c,M,N) in enumerate(S):
            if u == w or len({u,w,L,R}) < 3:
                continue
            diag = (0,w,v,x) if spoke_poles else (v,x,0,w)
            for j in (2,3):
                if rails(*diag,j):
                    for d in range(1,6):
                        if (b,R,M,c) in fan[w,d]:
                            out,inc = T[j,d]
                            out[i] |= bits[h]
                            inc[h] |= bits[i]
    return T

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def test(A,B):
    # P = AB. A state on both diagonals P and PA certifies P^k A
    # for EVERY k>=1, by inserting the two-sector return k-1 times.
    af,ar = A
    bf,br = B
    trace3 = pump = 0
    witness = None
    for i in range(n):
        y = next((y for y in indices(af[i]) if bf[y] & ar[i]), None)
        if y is None:
            continue
        trace3 += 1
        common = af[i] & br[i]
        if common:
            pump += 1
            if witness is None:
                z = next(indices(bf[y] & ar[i]))
                q = next(indices(common))
                witness = (S[i],S[q],S[y],S[z])
    return trace3,pump,witness

for spoke_poles in (True,False):
    T = tables(spoke_poles)
    print("rail poles:", "hub,fan apex" if spoke_poles else "consecutive v's",
          "| states", n)
    for m in (2,3):
        data = {(s,t):test(T[m,s],T[5-m,t])
                for s,t in product(range(1,6),repeat=2)}
        worst = min(data,key=lambda st:data[st][1])
        print("m",m,"trace3 range", min(x[0] for x in data.values()),
              max(x[0] for x in data.values()),
              "common-pivot range",data[worst][1],max(x[1] for x in data.values()),
              "pump failures",[st for st,x in data.items() if not x[1]])
        print("minimum at",worst,"(base, two-cycle middle, three-cycle middles):",
              data[worst][2])
```
