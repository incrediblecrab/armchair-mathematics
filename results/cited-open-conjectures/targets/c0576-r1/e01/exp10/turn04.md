```python
from collections import Counter
from itertools import product
from math import comb

q = 8
def mul(x,y):
    z=0
    while y:
        if y&1: z ^= x
        x,y=x<<1,y>>1
        if x&8: x ^= 0b1011
    return z
def tr(x):
    y=mul(x,x)
    return x^y^mul(y,y)
def dot(a,b):
    return mul(a[0],b[0])^mul(a[1],b[1])^mul(a[2],b[2])
def bits(B):
    while B:
        p=B&-B
        yield p
        B-=p
def one(B):
    assert B
    return B&-B

V=[(1,x,y) for x,y in product(range(q),repeat=2)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
A=list(product(range(q),repeat=3))
P=(1<<len(V))-1
E=(1<<(len(V)+len(A)))-1
inf={p:1<<i for i,p in enumerate(V)}
aff={p:1<<(len(V)+i) for i,p in enumerate(A)}
S={(1,0,d) for d in range(q) if tr(d)==0}|{(0,1,d) for d in range(q) if tr(d)==0}|{(1,1,d) for d in range(q) if tr(d)==1}
L={}; H={P:4}
for n in V:
    J=sum(inf[p] for p in V if dot(n,p)==0)
    L[J]=int(n in S)
    levels=[J]*q
    for p in A: levels[dot(n,p)] |= aff[p]
    for F in levels: H[F]=int(n in S)
for d in V:
    i=next(i for i in range(3) if d[i])
    for p in A:
        if p[i]: continue
        F=inf[d] | sum(aff[tuple(x^mul(t,y) for x,y in zip(p,d))] for t in range(q))
        L[F]=0

pL={p:[] for p in bits(E)}
pH={p:set() for p in bits(E)}
for F in L:
    for p in bits(F): pL[p].append(F)
for F in H:
    for p in bits(F): pH[p].add(F)
LH={}; HL={F:[] for F in H}
for F in L:
    p=one(F); z=one(F^p)
    LH[F]=pH[p]&pH[z]
    assert len(LH[F])==q+1
    for G in LH[F]: HL[G].append(F)
print("actual flats",len(pL),len(L),len(H),"outside-line incident height sums",
      sorted(Counter(sum(H[G] for G in LH[F]) for F in L if F&~P).items()))

# For each interval B<C, assign integer weights on C\B with sum h(C)-h(B)
# and intermediate sums >= h(F)-h(B). Concatenate the intervals of any flag.
# A rank-one gap has no inequalities and so needs no test.
directions=[inf[p] for p in [(1,0,0),(0,1,0),(1,1,0)]]
def verify(a):
    heights={0:0,E:a,**{}}; heights.update({p:0 for p in pL}); heights.update(L); heights.update(H)
    counts=Counter()
    def check(B,C,mid,initial,key):
        w=Counter(initial)
        rem=heights[C]-heights[B]-sum(w.values())
        assert rem>=0
        w[one(C&~B)]+=rem
        assert all(p&C and not p&B for p in w)
        for F in mid:
            assert sum(v for p,v in w.items() if F&p)>=heights[F]-heights[B]
        counts[key]+=1
    check(0,E,heights.keys()-{0,E},directions,"0:E")
    for F in L:
        check(0,F,bits(F),[],"0:L")
        obligations=[one(G&~F) for G in LH[F] for _ in range(H[G]-L[F])]
        check(F,E,LH[F],obligations,"L:E")
    for G in H:
        w=directions if G==P else ([one(G&P)] if H[G] else [])
        check(0,G,[*bits(G),*HL[G]],w,"0:H")
        for p in bits(G):
            J=[F for F in pL[p] if F& G==F]
            check(p,G,J,[one(F&~p) for F in J if L[F]],"p:H")
    for p in pL:
        if p&P:
            w=[one(F&~p) for F in pL[p] if L[F]]
            w+= [one(P&~p)]*(a-len(w))
        else:
            w=directions
        check(p,E,[*pL[p],*pH[p]],w,"p:E")
    vol=a**3-sum(x**3 for x in H.values())
    signed=comb(a-1,3)-sum(comb(x,3) for x in H.values())
    for F,b in L.items():
        d=a-sum(H[G] for G in LH[F])
        vol-=3*b*b*d+2*q*b**3
        signed+=(1-d)*comb(b,2)-2*q*comb(b+1,3)
    print("a",a,"nontrivial intervals certified",dict(counts),"volume",vol,"signed Euler",signed)
verify(4)
verify(5)
```
