```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
import sympy as sp

# Binary gamma rows from the exact flat recursion, indexed by addition orbit.
data = """
012 61 40300 1276739 5968287 3923939
014 73 47432 1474286 6802505 4429313
018 79 52675 1643941 7573208 4912304
036 99 65791 2017354 9160642 5873435
037 101 67564 2073867 9412862 6029462
0123 133 75700 2239433 10016571 6373346
0125 149 88730 2641730 11792077 7467580
0126 175 102489 3006416 13286063 8350307
0127 147 87009 2589381 11564962 7328942
0146 167 96445 2829002 12527724 7891829
0148 219 129167 3745928 16367924 10182245
0369 275 163539 4685576 20215804 12425564
01234 241 120288 3383756 14671237 9125828
01235 331 175069 4914939 21085405 12951703
01236 391 205065 5688876 24180072 14740742
01238 315 163767 4589984 19715464 12134696
01268 487 259409 7134044 29998046 18090784
01269 401 212926 5917423 25147212 15318293
01279 285 153148 4359375 18889251 11694585
01468 473 249750 6868807 28935035 17492623
"""
x = sp.Symbol("x")
def poly(g):
    return sp.Poly.from_list(list(reversed(g)),x,domain=sp.QQ)

def expand_gamma(g):
    return tuple(sum(c*comb(9-2*j,i-j) for j,c in enumerate(g)
                     if 0 <= i-j <= 9-2*j) for i in range(10))

e = (1,1004,40776,230144,176896)
A = [1]
for n in range(2,11):
    A = [(k+1)*(A[k] if k<len(A) else 0) +
         (n-k)*(A[k-1] if k else 0) for k in range(n)]
assert expand_gamma(e) == tuple(A)
print("field increment in ordinary coefficients equals A_10:",A)

def tri(*v): return tuple(sorted(v))
V = range(6)
T = frozenset([tri(i,(i+1)%5,5) for i in range(5)] +
              [tri(i,(i+1)%5,(i+3)%5) for i in range(5)])
O = sorted(set(combinations(V,3))-T)
copies = {frozenset(tri(*(p[i] for i in t)) for t in T) for p in permutations(V)}
print("labelled projective planes by intersection size with T:",
      sorted(Counter(len(T&C) for C in copies).items()))
def contained(key):
    E = T.union(O[int(i)] for i in key)
    return [C for C in copies if C <= E]

def intervals(g):
    iso = poly(g).intervals(eps=sp.Rational(1,10**16))
    assert len(iso)==4 and all(m==1 and ab[1]<0 for ab,m in iso)
    return [ab for ab,m in iso]

ei = intervals(e)
order = Counter()
envelopes = [[] for _ in range(4)]
for row in data.strip().splitlines():
    key,*cs = row.split()
    g = tuple(map(int,cs))
    planes = contained(key)
    b = len(planes)
    assert b == (2 if key in ("0369","01268") else 1)
    h = tuple(a+b*v for a,v in zip(g,e))
    if key=="0369":
        print("double relaxation example: additions", [O[int(i)] for i in key])
        print("second binary circuit-hyperplane:",sorted(next(C for C in planes if C!=T)))
        print("H2 and H3, ascending:",expand_gamma(g),expand_gamma(h))
    gi,hi = intervals(g),intervals(h)
    triplets = sorted((ab,tag) for tag,I in [('B',gi),('T',hi),('E',ei)] for ab in I)
    assert all(v[0][1] < w[0][0] for v,w in zip(triplets,triplets[1:]))
    order[''.join(tag for _,tag in triplets)] += 1
    for i in range(4):
        envelopes[i].extend((gi[i],hi[i]))

print("root order from -infinity (B=binary,T=ternary,E=increment):",order)
clusters = sorted([(min(a for a,b in I),max(b for a,b in I),f'fields{i+1}')
                   for i,I in enumerate(envelopes)] +
                  [(a,b,f'E{i+1}') for i,(a,b) in enumerate(ei)])
def separator(a,b):
    if a>=b: return None
    for q in range(1,100001):
        p = int(sp.floor(a*q))+1
        if p<b*q: return sp.Rational(p,q)
    return (a+b)/2
print("exact cuts between successive root clusters:")
for (lo,hi,name),(lo2,hi2,name2) in zip(clusters,clusters[1:]):
    print(name,name2,separator(hi,lo2))
```
