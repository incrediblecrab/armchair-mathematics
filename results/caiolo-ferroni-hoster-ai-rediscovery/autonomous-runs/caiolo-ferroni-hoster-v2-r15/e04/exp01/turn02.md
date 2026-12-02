```python
import sympy as sp
from collections import Counter
from fractions import Fraction
from math import gcd

t, m, n = sp.symbols("t m n")
data = {
    "AG": [
        (9765,1138266,12577437,21637502,3258976),
        (19530,2155225,23031315,38590335,5679954),
        (39060,4133372,42891709,70216884,10131278),
        (34335,3927360,42636269,72014972,10632128),
        (39060,4100604,42401053,69212132,9958566)],
    "PG": [
        (32768,3146240,29414456,43053084,5527440),
        (65536,5928192,53812288,77256088,9775440),
        (131072,11326336,100110816,141108168,17605620),
        (114688,10694016,99259764,145327664,18710820),
        (131072,11235200,99051792,139424360,17378460)],
    "extra-thin": [
        (19530,2155225,23031315,38590335,5679954),
        (39060,4133372,42891709,70216884,10131278),
        (78120,8010892,81037362,129941505,18417303),
        (68670,7576735,80191111,132745449,19263346),
        (78120,7896204,79368274,126633421,17867007)],
    "two-full": [
        (624960,41102420,322377289,434317572,54201158),
        (1249920,78569960,599654172,789679937,96570631),
        (2499840,152000080,1131737036,1460198881,175423543),
        (2192400,146327396,1159424867,1562578318,193527760),
        (2499840,150935120,1121090796,1443160245,172975719),
        (2187360,145935948,1156467479,1559192434,193213820),
        (2499840,150951504,1121213900,1443268145,172975719)],
    "three-full": [
        (1230390,73325219,522273248,640697181,73171488),
        (2460780,139791434,970734447,1167856953,131187439),
        (4921560,269909557,1830620004,2162574879,239251936),
        (4316130,259567937,1877978726,2326773449,266517746),
        (4921560,267933013,1813777892,2139449679,236356752),
        (4306365,258836317,1872377268,2319973243,265797726),
        (4921560,267962012,1813975360,2139643256,236370732)]
}
labels = ("shared-affine","shared-coloop","skew","cross-shared-coloop","cross-skew")
scales = (0,1,2,8,64,1024,65536,10**9)
cuts = (Fraction(-1),Fraction(-1,4),Fraction(-1,32))
cut_mins = [None]*3
summary = Counter()
sturm_outcomes = Counter()

def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    f = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    h = f.sqf_part()
    chain = h.sturm()
    signs = [sp.sign(p.LC()) for p in chain]
    return (f.degree(),h.degree(),
            variations([s*(-1)**p.degree() for s,p in zip(signs,chain)]),
            variations([sp.sign(p.TC()) for p in chain]),variations(signs))

for name, (B,X,*both) in data.items():
    for k,Z in enumerate(both):
        Y = ((39060,4100604,42401053,69212132,9958566)
             if name == "extra-thin" and k in (1,2) else X)
        U = tuple(x-b for b,x in zip(B,X))
        V = tuple(y-b for b,y in zip(B,Y))
        W = tuple(z-x-y+b for b,x,y,z in zip(B,X,Y,Z))
        basis = (B,U,V,W)
        for j,c in enumerate(cuts):
            signed = [(-1,1,-1)[j]*sum(a*c**i for i,a in enumerate(g)) for g in basis]
            cut_mins[j] = min(signed+([cut_mins[j]] if cut_mins[j] is not None else []))
        assert min(min(g[0],g[-1]) for g in basis) > 0
        e,d,c,b,a = [sp.Poly(p+u*m+v*n+w*m*n, m,n, domain=sp.ZZ)
                     for p,u,v,w in zip(*basis)]
        I = 12*a*e-3*b*d+c*c
        J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
        disc27 = 4*I**3-J**2
        co = disc27.coeffs()
        assert disc27.eval({m:0,n:0}) == 27*sp.discriminant(sum(z*t**i for i,z in enumerate(B)),t)
        pos = sum(int(z>0) if isinstance(z,bool) else (1 if z>0 else 0) for z in co)
        summary["families"] += 1
        summary["positive_bivariate_coefficients"] += pos
        summary["negative_bivariate_coefficients"] += len(co)-pos
        summary["strictly_positive_full_tensor"] += int(pos==49 and len(co)==49)
        roots_on_slices = 0
        for M in scales:
            D = disc27.eval(m,M)
            intervals = D.intervals(eps=sp.Rational(1,16),inf=0)
            roots_on_slices += len(intervals)
            samples = {0,1,10**9}
            for (lo,hi),mult in intervals:
                samples.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
            for N in sorted(samples):
                g = [p+M*u+N*v+M*N*w for p,u,v,w in zip(*basis)]
                result = sturm(g)
                sturm_outcomes[result] += 1
                if D.eval(N) == 0:
                    summary["integer_discriminant_zeros_tested"] += 1
                if result[2]-result[3] != result[1]:
                    print("FAIL",name,labels[k],M,N,g,result,flush=True)
            summary["slices"] += 1
        summary["nonnegative_discriminant_roots_on_slices"] += roots_on_slices
        print(name,labels[k],"bidegree",disc27.degree_list(),"disc coefficients +/-",
              (pos,len(co)-pos),"slice roots",roots_on_slices,
              "mixed difference",W if name=="AG" else "-",flush=True)
print("totals",dict(summary))
print("squarefree Sturm (degree,squarefree degree,V(-inf),V(0),V(+inf))",dict(sturm_outcomes))
print("minimum sign-corrected values across all 4 coefficient polynomials and all families",
      list(zip(map(str,cuts),map(str,cut_mins))))
```
