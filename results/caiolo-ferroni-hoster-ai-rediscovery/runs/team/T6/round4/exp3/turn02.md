```python
from fractions import Fraction as Q
from math import comb
from itertools import pairwise
import sympy as sp

# Entries are (extra slopes beyond 0,1,infinity; labeled orbit size; Gamma ascending).
rows = {
    8: [
        ((2,),126,(3552,39906,40010)),
        ((2,3),126,(7648,69688,63252)),
        ((2,3,4),84,(13032,101430,85206)),
    ],
    16: [
        ((2,),2040,(1742848,51090176,188902278,99052506)),
        ((6,),340,(1747968,51270676,189465468,99363336)),
        ((6,7),68,(5330944,126560096,420555480,205643484)),
        ((2,4),2040,(5433344,129093536,428686120,209450724)),
        ((2,6),4080,(5469184,130023616,431517180,210814074)),
        ((2,3,4),2040,(12117760,245158776,753125442,347202942)),
        ((2,3,8),8160,(12180480,246425336,756919022,348759972)),
        ((2,6,7),816,(12125440,245268616,753419922,347345412)),
        ((2,6,11),1360,(12185600,246564136,757164382,348819672)),
    ],
}
x = sp.Symbol("x")

def scaled(g,u):
    p,q = u.numerator,u.denominator
    return sum(a*(-p)**i*q**(len(g)-1-i) for i,a in enumerate(g))

for q, cases in rows.items():
    D = 2*(q.bit_length()-1)-1
    cuts = [Q(0), Q(1,4), Q(3,2)] + ([Q(2)] if q==16 else [])
    margins, groups = [], {}
    for slopes, orbit, g in cases:
        k = 3+len(slopes)
        signs = [(-1)**j*scaled(g,u) for j,u in enumerate(cuts)]
        assert min(signs)>0
        margins.append(signs)
        H = sp.Poly(sum(a*x**i*(1+x)**(D-2*i) for i,a in enumerate(g)),x)
        assert H.degree()==D and H.gcd(H.diff()).degree()==0
        assert H.count_roots(-sp.oo,0)==D
        bins = []
        for j,(left,right) in enumerate(pairwise(cuts)):
            lo,hi = int(10000*left),int(10000*right)
            while hi-lo>1:
                mid=(lo+hi)//2
                val = (-1)**j*scaled(g,Q(mid,10000))
                assert val!=0
                if val>0:
                    lo=mid
                else:
                    hi=mid
            bins.append((lo,hi))
        groups.setdefault(k,[]).append(bins)
    print("q",q,"labeled",sum(orbit for _,orbit,_ in cases),
          "distinct Gamma",len({g for _,_,g in cases}),
          "cuts",list(map(str,cuts)),"minimum signed cleared evaluations",list(map(min,zip(*margins))))
    previous = None
    for k, entries in groups.items():
        assert sum(orbit for slopes,orbit,_ in cases if 3+len(slopes)==k)==comb(q+1,k)
        hull = [(min(l for l,h in col),max(h for l,h in col)) for col in zip(*entries)]
        if previous is not None:
            print("all root magnitudes strictly increase from",k-1,"to",k,":",
                  all(h<l for (_,h),(l,_) in zip(previous,hull)))
        print("k",k,"common open root-magnitude brackets in units of 1/10000:",hull)
        previous=hull
```
