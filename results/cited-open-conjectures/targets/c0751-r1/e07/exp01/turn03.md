```python
from itertools import product
from collections import Counter

def star(P):
    return {-x for x in P}

def mul(P,Q):
    R=set()
    for x in P:
        for y in Q:
            R.symmetric_difference_update((x+y,))
    return R

def shift(P,t):
    return {x+t for x in P}

def masks(C):
    return [(i,{x for j,x in enumerate(C) if i>>j&1}) for i in range(1,1<<len(C))]

# A=P_{-L}, B=P_R, E=A M+B M*. For an integral horizontal
# slope h outside the box of all other layer-pair slopes, E_h=0.
# M-D slopes are integral since all middle cells agree with D mod 2.
for k in (5,9,10,11):
    for j in (1,k):
        lo,hi=-3*j-2,3*j+1
        m=6*j+5
        elo,ehi=(-1-m)//2,(-1+m)//2
        # The x or z support bound on A*E+B E* forces AA*=BB*:
        # (AA*+BB*)M=A*E+B E*, and AA*+BB* is reciprocal.
        assert max(-lo+ehi,hi-elo)<m
        assert elo<lo<=hi<ehi
        assert elo<=(-1+lo)/3<=(-1+hi)/3<=ehi
        print("k,axis parameter",k,j,"outer",(lo,hi),"M",(-m,m),
              "E",(elo,ehi),"resultant max",max(-lo+ehi,hi-elo))

# At the two extreme z rows of E only a middle-apex collision
# contributes besides A M + B M*. Thus E_hi^2 = X^D M_low^*,
# E_lo^2 = X^D M_high^* (polynomials in the horizontal x coordinate).
# a=A_low^*, b=B_low^*, c=A_high, d=B_high. Extreme terms of
# AA*=BB* and A*E=B E* and the zero outermost terms of E imply
# ac=bd, d^3=X^(2D) a^2 c, b^3=X^(-2D) c^2 a.
F=masks([-5,-2,1,4])
quad=[]
for (ia,A),(ib,B),(ic,c),(id,d) in product(F,repeat=4):
    a,b=star(A),star(B)
    if mul(a,c)!=mul(b,d): continue
    if mul(mul(d,d),d)!=shift(mul(mul(a,a),c),-2): continue
    if mul(mul(b,b),b)!=shift(mul(mul(c,c),a),2): continue
    quad.append((ia,ib,ic,id))
print("extreme z rows (Alo,Blo,Ahi,Bhi), masks on (-5,-2,1,4):",len(quad))
print(quad)

# Extreme middle z rows must simultaneously satisfy both polynomial
# equations and omit x=1. Record the surviving endpoint masks exactly.
C=[x for x in range(-11,12,2) if x!=1]
mid=masks(C)
outer=dict(F)
ends=[]
for ia,ib,ic,id in quad:
    A,B,c,d=[outer[i] for i in (ia,ib,ic,id)]
    lookup={frozenset(mul(B,star(H))):(ih,H) for ih,H in mid}
    for il,L in mid:
        hit=lookup.get(frozenset(mul(A,L)))
        if hit is None: continue
        ih,H=hit
        if mul(c,H)!=mul(d,star(L)):continue
        El={(-1-x)//2 for x in H}
        Eh={(-1-x)//2 for x in L}
        if mul(star(A),Eh)!=mul(d,star(El)):continue
        if mul(star(c),El)!=mul(B,star(Eh)):continue
        ends.append((ia,ib,ic,id,il,ih))
print("endpoint branches",len(ends),"by outer",sorted(Counter(e[:4] for e in ends).items()))
print("unequal extremes examples", [e for e in ends if e[0]!=e[1]][:10])
```
