```python
from math import comb
from functools import cache
from collections import Counter

def direct(q, m, k, R):
    # Z[i,j] is the number of type-j flats above one specified type-i flat.
    # Row sums on types commute with convolution; interval rank depends only
    # on the types. Thus Z^{-1} gives the aggregated Möbius function.
    n = [(q**a-1)//(q-1) for a in range(m+1)]
    assert R <= min(n[m], m+k) and k <= n[m]
    ga = [[1]]
    for b in range(1,m+1):
        ga.append([1]+[ga[b-1][a-1]+q**a*ga[b-1][a] for a in range(1,b)]+[1])
    types = set()
    for a in range(m+1):
        for s in range(a, min(n[a], R-1, a+k-1)+1):
            types.add((s,a,s))
        r = min(n[a],a+k)
        if r < R:
            types.add((r,a,n[a]))
    T = sorted(types)+[(R,m,n[m])]
    N = len(T)
    assert T[0] == (0,0,0)

    @cache
    def choose(n,s):
        return comb(n,s)
    Z = []
    for i,(r,a,s) in enumerate(T):
        row = {i:1}
        for j in range(i+1,N):
            u,b,t = T[j]
            if j == N-1:
                row[j] = 1
            elif u > r and b >= a and t-s >= b-a:
                mult = ga[m-a][b-a]
                if t != n[b]:
                    mult *= sum(ga[b-a][v-a]*(-1)**(b-v)
                                * q**comb(b-v,2)*choose(n[v]-s,t-s)
                                for v in range(a,b+1))
                assert mult >= 0
                if mult:
                    row[j] = mult
        Z.append(row)

    mu = [None]*N
    H = [None]*N
    for i in reversed(range(N)):
        rank = T[i][0]
        mu_i = {i:1}
        for j,w in Z[i].items():
            if j != i:
                for h,v in mu[j].items():
                    mu_i[h] = mu_i.get(h,0)-w*v
        mu[i] = {h:v for h,v in mu_i.items() if v}
        if i == N-1:
            H[i] = [1]
            continue
        # (chi^rev)_{i,j} = sum_h mu_{i,h} Z_{h,j} x^(rank(h)-rank(i)).
        K = {j:[0]*(T[j][0]-rank+1) for j in Z[i] if j != i}
        for h,v in mu[i].items():
            e = T[h][0]-rank
            for j,w in Z[h].items():
                if j != i:
                    K[j][e] += v*w
        p = [0]*(R-rank)
        for j,coeff in K.items():
            d = len(coeff)-1
            assert sum(coeff) == 0
            twist = (-1)**d
            red = 0
            # Divide the sign-twisted polynomial by x-1 and solve
            # H = -bar(K)^{-1} using the -1 diagonal.
            for e in range(d):
                red -= twist*coeff[e]
                if red:
                    for l,v in enumerate(H[j]):
                        p[e+l] += red*v
        assert p == p[::-1] and p[0] > 0
        H[i] = p

    a, g = H[0].copy(), []
    for i in range((R-1)//2+1):
        c = a[i]
        g.append(c)
        for j in range(R-2*i):
            a[i+j] -= c*comb(R-1-2*i,j)
    assert not any(a)
    while g[-1] == 0:
        g.pop()
    return H[0], tuple(g)

def sturm(g):
    d = len(g)-1
    # Outward-rounded exact integer bounds on successive monic Sturm remainders.
    for bits in (192,384,768,1536):
        S = 1 << bits
        def bound(p):
            return [x*S//p[-1] for x in p],[-((-x*S)//p[-1]) for x in p]
        if min(g)<=0:
            break
        al,au = bound(g)
        bl,bu = bound([i*g[i] for i in range(1,len(g))])
        while len(bl)>1:
            cl,cu = al[-2]-bu[-2],au[-2]-bl[-2]
            if cl<0:
                break
            lo = [((bl[i-1] if i else 0)-au[i])*S+cl*bl[i] for i in range(len(bl)-1)]
            hi = [((bu[i-1] if i else 0)-al[i])*S+cu*bu[i] for i in range(len(bu)-1)]
            if min(lo)<=0:
                break
            al,au = bl,bu
            bl = [v*S//hi[-1] for v in lo[:-1]]+[S]
            bu = [-((-v*S)//lo[-1]) for v in hi[:-1]]+[S]
        else:
            return d,d,0
    from sympy import Poly, symbols, ZZ
    f = Poly.from_list(g[::-1], gens=symbols('t'), domain=ZZ).sqf_part()
    seq = [f,f.diff()]
    while seq[-1].degree()>0:
        b = seq[-1]
        rem = -seq[-2].prem(b if b.LC()>0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def variations(xs):
        signs = [bool(x>0) for x in xs if x]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (int(f.degree()),variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.TC() for p in seq]))

def run():
    expected = {
        3:(3016274176,789973102616,12375248197116,26556422533652,4685908166512),
        4:(3379143592,893179064930,14056538972772,30263723908472,5354209811896),
        5:(3381098545,893853524366,14068750207479,30292860030620,5359817454937)
    }
    for k,target in expected.items():
        h,g = direct(2,6,k,9)
        assert g == target
        vals = [sum(x*(-1)**i*b**(4-i) for i,x in enumerate(g)) for b in (64,4,1)]
        print("direct threshold check",k,"b^4 G(-1/b), b=64,4,1:",vals,
              "Sturm",sturm(g),flush=True)

    groups = Counter()
    for q in (2,3,4,5,8):
        for m in range(2,5):
            n = [(q**a-1)//(q-1) for a in range(m+1)]
            for R in range(15,min(40,n[m])+1):
                amin = next(a for a,s in enumerate(n) if s>=R)
                for k in range(max(1,R-m),R-amin):
                    h,g = direct(q,m,k,R)
                    sd,vm,vz = sturm(g)
                    if vm-vz != sd:
                        print("CANDIDATE", (q,m,k,R), "H",h,"gamma",g,"Sturm",(sd,vm,vz))
                        return
                    groups[q] += 1
    print("remaining m<5 nonuniform cases for the all-m rank-40 result",dict(groups),flush=True)

    stats = Counter()
    for q in (7,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43):
        for k in (q-2,q-1,q):
            R = q+4
            h,g = direct(q,6,k,R)
            sd,vm,vz = sturm(g)
            if vm-vz != sd:
                print("CANDIDATE", (q,6,k,R), "H",h,"gamma",g,"Sturm",(sd,vm,vz))
                return
            stats["passed"] += 1
            stats["repeated_gamma"] += int(sd != len(g)-1)
        if q in (16,32,43):
            print("larger-q direct inversions through q =",q,dict(stats),flush=True)

run()
```
