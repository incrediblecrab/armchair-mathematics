```python
from itertools import combinations
from math import comb, factorial
from fractions import Fraction
import sympy as sp

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

def variations(values):
    signs = [1 if a > 0 else -1 for a in values if a != 0]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def check(n, mode):
    # Disjoint-plane minimizers from turn 3. Distinguish q0,q1,q2
    # on the long line; all other points of that line are interchangeable.
    M = 256
    na = n-8
    q = [1,2,4] + [M<<i for i in range(na)]
    L = sum(q)
    a, B, e = 8, (16,32,64), 128
    A, Bp = L|a, sum(B)
    E = (1<<n)-1
    oldlines = {L} | {u|v for u,v in combinations(bits(E^e),2) if (u|v)&~L}
    oldplanes = {A,Bp} | {L|b for b in B}
    oldplanes.update(z|a|b for z in q for b in B)
    oldplanes.update(z|b|c for z in bits(A) for b,c in combinations(B,2))
    if mode == "free":
        chosen = set()
    elif mode == "break":
        chosen = {a|q[2*j%3]|B[j] for j in range(3)}
        chosen.update(q[(i+j)%3]|B[i]|B[j] for i,j in combinations(range(3),2))
    elif mode == "retain":
        chosen = {L|B[0], a|q[2]|B[1], a|q[1]|B[2], q[0]|B[1]|B[2]}
    else:
        raise ValueError(mode)
    assert chosen <= oldplanes-{A,Bp}
    assert all((u&v).bit_count()<=1 for u,v in combinations(chosen,2))
    lines = oldlines | {e|u for u in bits(E^e)}
    planes = {p|e if p in chosen else p for p in oldplanes}
    planes.update(e|l for l in oldlines if not any(l&~p==0 for p in chosen))
    pair = {}
    for l in lines:
        for u,v in combinations(bits(l),2):
            assert (u|v) not in pair
            pair[u|v] = l
    triples = set()
    for p in planes:
        for u,v in combinations(bits(p),2):
            assert pair[u|v]&~p==0
        for u,v,w in combinations(bits(p),3):
            if not w & pair[u|v]:
                assert (u|v|w) not in triples
                triples.add(u|v|w)
    assert len(pair)==comb(n,2)
    assert len(triples)==comb(n,3)-sum(comb(l.bit_count(),3) for l in lines)

    def ix(s):
        return (s>>8).bit_count()*M + (s%M)
    N = M*(1+na)
    rank = bytearray([4])*N
    for v,flats in ((3,planes),(2,lines),(1,list(bits(E))),(0,[0])):
        for j,s in {divmod(ix(f),M) for f in flats}:
            for t in submasks(s):
                for k in range(j+1):
                    rank[k*M+t] = v
    cover = sum(rank[ix(E^p)]<4 for p in planes)
    assert bool(cover)==(mode=="retain")
    r = n-4
    levels = [[] for _ in range(r+1)]
    for i,v in enumerate(rank):
        k,s = divmod(i,M)
        if (not k or rank[i-M]==v) and all(rank[i-b]==v for b in bits(s)):
            levels[k+s.bit_count()-v].append((i,k,s))
    assert levels[0]==[(0,0,0)] and levels[r]==[(N-1,na,M-1)]
    count = sum(comb(na,k) for level in levels for _,k,_ in level)

    # Integer DH*=V evaluations; reconstruct H* by forward differences.
    # No coefficient-size assumption or flag-weight table enters this check.
    kernels = []
    for v,level in enumerate(levels[:-1]):
        js = sorted({j for _,j,_ in level})
        factors = [[(j,comb(k,j)) for j in js if j<=k] for k in range(na+1)]
        kernels.append((js,factors))
    def evalH(x):
        H = [0]*N
        D = [(-1)**u*sum(x**j for j in range(u+1)) for u in range(r+1)]
        for v,level in enumerate(levels):
            for i,_,_ in level:
                H[i] += (-x)**v
            if v==r:
                break
            js,factors = kernels[v]
            rows = {j:[0]*M for j in js}
            for i,j,s in level:
                rows[j][s] = H[i]
            for z in rows.values():
                for h in range(8):
                    b = 1<<h
                    for start in range(b,M,2*b):
                        for s in range(start,start+b):
                            z[s] += z[s-b]
            for w in range(v+1,r+1):
                c = D[w-v]
                for i,k,s in levels[w]:
                    H[i] -= c*sum(mult*rows[j][s] for j,mult in factors[k])
        return H[-1]

    x = sp.Symbol("x")
    y = [evalH(i) for i in range(r)]
    p = sp.Poly(0,x,domain=sp.QQ)
    falling = sp.Poly(1,x,domain=sp.QQ)
    for k in range(r):
        p += falling*sp.Rational(y[0],factorial(k))
        falling *= sp.Poly(x-k,x)
        y = [b-a for a,b in zip(y,y[1:])]
    p = p.set_domain(sp.ZZ)
    assert p.degree()==r-1 and p.all_coeffs()==p.all_coeffs()[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(int(p.nth(j))-sum(comb(r-1-2*i,j-i)*c for i,c in enumerate(g)))
    sf = p.sqf_part()
    chain = [sf,sf.diff().primitive()[1]]
    while chain[-1].degree()>0:
        u,v = chain[-2:]
        w = -u.prem(v)
        if v.LC()<0 and (u.degree()-v.degree()+1)%2:
            w = -w
        assert not w.is_zero
        chain.append(w.primitive()[1])
    V = (variations(f.LC()*(-1)**f.degree() for f in chain),
         variations(f.TC() for f in chain), variations(f.LC() for f in chain))
    if n==14:
        expect = {"free":(253,177799,5767491,27305662,18096575),
                  "break":(247,171775,5522835,25924798,17035199)}
        assert tuple(g)==expect[mode]
    if n==30:
        t = Fraction(-253,131072)
        refden = 3071649170359209635749877596682729388455172154692228821581922842039974015
        target = {
            "free": Fraction(197440586768907740916654379264573041023580023414442116883326732726112769,refden),
            "retain": Fraction(166762324171840520029510072467837020316414687825887076486525035941698439,refden),
            "break": Fraction(39269350749260070998246571121275242190270267357695760885635385650460365,refden//5)
        }
        def at(z):
            return sum(c*t**i for i,c in enumerate(z))
        free30 = (1901,94606656567,3057414398489267,4701945438052608766,1254262380718522310763,
                  98168524234111446281292,2895760338732333378377304,36505040661072668357372094,
                  207594360377416643158467068,532063119048254161268478229,577912871803260181365076761,
                  226172006626785218828117122,20741844689486691402913007)
        assert at(g)*target["free"]==at(free30)*target[mode]
    print(n,mode,"planes",len(planes),"planes with nonspanning complement",cover,
          "dual flats",count,"orbits",sum(map(len,levels)),
          "square-free degree",sf.degree(),"Sturm",V,"Gamma",tuple(g),flush=True)

for n,modes in ((14,("free","break")),(30,("free","break","retain"))):
    for mode in modes:
        check(n,mode)
```
