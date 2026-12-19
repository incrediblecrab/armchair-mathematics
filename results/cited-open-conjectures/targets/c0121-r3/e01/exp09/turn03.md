```python
from math import comb, gcd
from collections import defaultdict
import sympy as S

a,b,c,d,h,e,f = S.symbols("a b c d h e f")
U,V = (1+b)/(e*h),(1+d)/(f*h)
p35,p08,p27 = h*U,h*V,(a*c+b*d)/h
p26,p17 = (b+p27)/c,(d+p27)/a
p36,p18 = (1+p35*p26)/b,(1+p08*p17)/d
p03,p37 = (a*p35+h)/b,(c+p35*p27)/b
p38 = (p03+p08*p37)/d
checks = [b*c*p36 - (c*(1+a*U)+b*U*(h+d)),
          a*d*p18 - (a*(1+c*V)+d*V*(h+b)),
          b*d*p38 - h*((1+a*U)*(1+c*V)+b*d*U*V)]
print("Ptolemy minus proposed factors:", [S.cancel(x) for x in checks], flush=True)

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def test(r,s,t,I,J,m,B,D,k):
    H = defaultdict(int)
    for i in range(min(r,m)+1):
        for j in range(min(s,m-i)+1):
            l = m-i-j
            if l > t:
                continue
            base = C(r,i)*C(s,j)*C(t,l)
            # At fixed m, the two remaining binomials are separate
            # diagonal operators on the x and y exponents of e_m.
            W = base*C(s+t-m+i,s+t-J)*C(r+t-m+j,r+t-I)
            assert W == base*C(r+t-i-l,I-i-l)*C(s+t-j-l,J-j-l)
            for u in range(i+1):
                for v in range(j+1):
                    H[u,v] += W*C(i,u)*C(j,v)
    hs, bs, ds = ([0]*(m+1) for _ in range(3))
    for (u,v),w in H.items():
        wb,wd = C(I,B-m+v),C(J,D-m+u)
        hs[u+v] += w*wb*wd
        if u+v == k:
            bs[u] += w*wd
            ds[v] += w*wb
    def times_binomial(seq,n):
        return [sum(seq[i]*C(n,g-i) for i in range(len(seq)))
                for g in range(len(seq)+n)]
    # Before denominator shifts, b,d exponents start at m-k.
    bs,ds = times_binomial(bs,I),times_binomial(ds,J)
    assert hs[k] == bs[B-m+k] == ds[D-m+k] != 0
    z = S.Symbol("z")
    def roots(seq):
        lo = next(i for i,v in enumerate(seq) if v)
        hi = max(i for i,v in enumerate(seq) if v)
        data = seq[lo:hi+1]
        g = gcd(*data)
        p = S.Poly.from_list([v//g for v in reversed(data)],z)
        sq = p.sqf_part()
        neg = int(sq.count_roots(-S.oo,0))
        assert neg == sq.degree()
        return lo,hi,neg
    print("r,s,t,I,J,m,B,D,k:",(r,s,t,I,J,m,B,D,k),
          "shared Laurent coefficient:",hs[k],
          "(lo,hi,distinct negative roots after stripping zeros) for h,b,d:",
          list(map(roots,(hs,bs,ds))),flush=True)

for args in [(11,13,9,15,14,12,16,16,6),
             (17,2,3,17,5,16,21,15,7),
             (2,17,3,5,17,16,15,21,7),
             (13,14,2,15,16,29,32,31,14)]:
    test(*args)
```
