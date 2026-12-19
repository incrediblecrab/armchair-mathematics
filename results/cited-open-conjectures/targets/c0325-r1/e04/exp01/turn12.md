```python
from collections import Counter
from itertools import combinations, product
from math import comb

small = [
(7,7,[32256,1138,912,2073,4133,16460,134,296,577,1160,1281,2208,2308,4288,4354,8202,8212,8321,8512,16387,16400,16416,16512,16640]),
(7,7,[217,4198,11394,13072,259,416,522,644,1044,1344,2096,2624,5128,6145,8197,8232,16396,16402,16417,17920,18688,20608,16448,24576]),
(7,7,[636,32256,145,322,642,769,1027,1156,1312,2053,2066,2208,2312,4106,4129,4288,4356,8226,8257,8328,8464,16390,16393,16768,16400,16416,16448]),
(7,7,[16508,32256,133,266,518,521,656,832,1041,1154,1312,2066,2081,2240,2308,4130,4161,4232,4368,8258,8352,8449,16387,16768]),
(7,7,[16508,32256,133,290,518,521,704,784,1034,1041,1184,1284,2066,2081,2184,2368,4161,4226,4360,8258,8336,8449,16387,16768]),
(8,7,[64512,1196,2243,4117,8218,32880,289,584,1344,1552,2320,2592,4130,4360,4736,8260,8576,8705,16528,16644,16898,32774,32777,33536,32896]),
(8,7,[64512,1196,2243,4117,8218,32880,289,584,1282,1552,2320,2564,4480,4640,8512,8832,16418,16452,16528,16648,16897,32774,32777,33536,32896]),
]
targets = [
(7,9,[58888,65660,2752,5440,8199,8608,18704,37008,79872,137,266,530,1041,2081,3074,4130,4609,16449,16514,20484,32834,33025,34820,66304,66688,65537,65538,81920,98304]),
(7,9,[47248,50976,65660,32775,137,273,386,530,704,1090,1156,2058,2368,2561,4130,4356,5121,8225,8708,9224,16449,18436,20488,24578,68608,70144,73984,82048,65537,65538,98304]),
(8,8,[273,608,1090,1153,1796,2218,2368,2576,4308,4360,4609,8199,8240,8576,8712,16457,16672,16898,32792,32804,33026,33408,65548,65554,65569,130048])
]

def completed(n,L):
    F=set(L)
    for i,j in combinations(range(n),2):
        s=(1<<i)|(1<<j)
        count=sum((e&s)==s for e in F)
        assert count<=1
        if not count:F.add(s)
    return F

def sign_test(n,F):
    # No reorientation or gauge assumption: reduce each product comparison
    # directly by the row space of the geometric line identities over F_2.
    triples={}
    for i,j,k in combinations(range(n),3):
        m=(1<<i)|(1<<j)|(1<<k)
        if any((e&m)==m for e in F):continue
        pos=1<<(1+len(triples)//6)
        for t in ((i,j,k),(j,k,i),(k,i,j)):triples[t]=pos
        for t in ((j,i,k),(i,k,j),(k,j,i)):triples[t]=pos^1
    piv={}
    def insert(r):
        while r>1:
            i=r.bit_length()-1
            if i not in piv:piv[i]=r;return
            r^=piv[i]
        assert r==0
    for e in sorted(F):
        I=[i for i in range(n) if e>>i&1]
        if len(I)<3:continue
        O=[i for i in range(n) if not(e>>i&1)]
        h=O[0];i,j=I[:2]
        for a,b in combinations(I,2):
            for x in O[1:]:
                insert(triples[i,j,h]^triples[a,b,h]^triples[i,j,x]^triples[a,b,x])
    rem=[1]
    for i in range(1,len(triples)//6+1):
        if i not in piv:rem.append(1<<i);continue
        r=piv[i]^(1<<i);v=0
        while r:
            bit=r&-r;r-=bit;v^=rem[bit.bit_length()-1]
        rem.append(v)
    def red(v):return rem[v.bit_length()-1]^(v&1)
    constraints=set();fixed=[]
    for I in combinations(range(n),5):
        for h in I:
            a,b,c,d=[k for k in I if k!=h]
            args=[]
            for x,y,z in (((h,a,b),(h,c,d),0),((h,a,c),(h,b,d),1),((h,a,d),(h,b,c),0)):
                args.append(red(triples[x])^red(triples[y])^z if x in triples and y in triples else None)
            nonzero=[t for t in args if t is not None]
            if not nonzero:continue
            ds=set(t^nonzero[0] for t in nonzero[1:])-{0}
            if 1 in ds:continue
            if not ds:fixed.append((h,a,b,c,d,tuple(t is not None for t in args)))
            else:constraints.add(tuple(sorted(ds)))
    if fixed:return "fixed contradiction",len(fixed),fixed[0]
    # Brute force in the space of product comparisons, not individual signs.
    basis={};eqs=[]
    def index(r):
        constant=r&1;r^=constant;v=constant
        while r:
            i=r.bit_length()-1
            if i not in basis:basis[i]=(r,2<<len(basis))
            s,b=basis[i];r^=s;v^=b
        return v
    for c in constraints:eqs.append(tuple(index(t) for t in c))
    assert len(basis)<=18
    satisfying=sum(all(any(((2*i+1)&t).bit_count()%2 for t in c) for c in eqs)
                   for i in range(1<<len(basis)))
    return "comparison-space enumeration",len(basis),satisfying

for h,(a,b,L) in enumerate(small+targets):
    n=a+b+1;F=completed(n,L)
    st=sign_test(n,F)
    print("deletion" if h<len(small) else "target",h,(a,b),"GP result",st,flush=True)
    assert st[0]=="fixed contradiction" or st[-1]==0

def det(u,v,w):
    return (u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])
            +u[2]*(v[0]*w[1]-v[1]*w[0]))

# Positive controls at precisely the target sizes. Normals are p, R_i, B_j,
# in this order; the base is the region containing (2,-1,-1).
for a,b in ((7,9),(8,8)):
    P=[(1,0,0)]+[(i,1,0) for i in range(1,a+1)]+[(j,0,1) for j in range(1,b+1)]
    n=len(P)
    parts=(1,((1<<a)-1)<<1,((1<<b)-1)<<(a+1))
    assert all(det(P[0],P[i],P[j]) for i in range(1,a+1) for j in range(a+1,n))
    F={sum(1<<k for k in range(n) if det(u,v,P[k])==0) for u,v in combinations(P,2)}
    flats=F|{(1<<n)-1}|{1<<i for i in range(n)}
    assert all(any((e&c).bit_count()==1 for c in parts) for e in flats)
    def mask(x,y,z):
        dots=[x*i+y*j+z*k for i,j,k in P]
        assert all(dots)
        return sum((v<0)<<i for i,v in enumerate(dots))
    # Scaling by a positive constant puts every point in one of x=+2,-2.
    # The odd ordinates below sample every interval cut out on the +2 slice.
    T={mask(sign*2,sign*(-1-2*i),sign*(-1-2*j))
       for i,j,sign in product(range(a+1),range(b+1),(1,-1))}
    base=mask(2,-1,-1)
    M=sorted((t^base for t in T),key=lambda q:(q.bit_count(),q))
    H=tuple(sum(q.bit_count()==k for q in M) for k in range(n+1))
    target=tuple(sum(i+j+l==k for i,j,l in product(range(2),range(a+1),range(b+1)))
                 for k in range(n+1))
    assert H==target
    up=[sum(1<<j for j,y in enumerate(M) if x&~y==0) for x in M]
    principal=set(up)
    assert all((u&v) in principal for u,v in combinations(up,2))
    print("real positive control",(a,b),"nonempty-rank flats",len(flats),
          "base mask",base,"histogram",H,"unique joins of distinct pairs",comb(len(M),2))
```
