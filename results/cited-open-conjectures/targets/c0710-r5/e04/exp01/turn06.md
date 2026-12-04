```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import gcd, prod, isqrt, comb
from fractions import Fraction as F
from collections import Counter, defaultdict

# Complete sextic lists from turns 4 and 5. z=-T; each list also includes
# all six branch points and z=infinity (both signs of Y at infinity).
empty = """012356 012347 012457 012378 013478 023579 023468 014569
012578 013469 012389 012689 012679 013458 012479 012369 013459 012459
014679 023569 013579 012349 012345 012456 023457 012567 012678 014589
013578 023568 012789 034569""".split()
extras = {tag: () for tag in empty}
extras.update({"013679": ("9",), "012348": ("-4/3",), "013479": ("-7/3",),
               "012346": ("-12/7",), "012357": ("-5/3",), "012467": ("14",),
               "012469": ("-16","-3/2"), "014568": ("-10/3",),
               "012368": ("-18/11",), "012458": ("-20/13",),
               "023458": ("-20/7",), "013569": ("-15/7",)})
assert len(extras)==44
def square(z):
    z=F(z)
    return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
seed={}
for tag,T in extras.items():
    H=tuple(map(int,tag))
    Z={None,*map(F,H),*(-F(t) for t in T)}
    assert all(square(prod(z-h for h in H)) for z in Z if z is not None)
    seed[H]=Z

def affine(S):
    lo,hi=S[0],S[-1]
    d=gcd(*(h-lo for h in S))
    K=tuple((h-lo)//d for h in S)
    R=tuple((hi-h)//d for h in reversed(S))
    return (K,lo,d) if K<=R else (R,hi,-d)

# Use ALL rational fractional linear equivalences, but do not identify
# quadratic twists. In a cyclic real ordering, the image of the six sorted
# branch points must be one of the twelve rotations/reflections.
@lru_cache(None)
def char(n):
    assert n and abs(n)<=28
    s=int(n<0); n=abs(n)
    for i,p in enumerate((2,3,5,7,11,13,17,19,23),1):
        while n%p==0:
            s^=1<<i
            n//=p
    assert n==1
    return s
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
def canonical_model(H):
    best=frame=None
    for A in (H,H[::-1]):
        for i in range(6):
            J=A[i:]+A[:i]
            h0,h1,h2=J[:3]
            u,v=h1-h2,h1-h0
            # X=u(z-h0)/(v(z-h2)). The transformed sextic has degree 5.
            # Its leading coefficient is u(h0-h2)*v^5*prod_{h!=h2}(h-h2).
            twist=char(u)^char(h0-h2)^char(v)^reduce(xor,(char(h-h2) for h in H if h!=h2))
            key=tuple(rat(u*(h-h0),v*(h-h2)) for h in J[3:])+(twist,)
            if best is None or key<best:
                best,frame=key,(u,-u*h0,v,-v*h2)
    return best,frame
def mob(M,z):
    a,b,c,d=M
    if z is None: return F(a,c) if c else None
    return (a*z+b)/(c*z+d) if c*z+d else None
def inverse(M):
    a,b,c,d=M
    return d,-b,-c,a

raw={}
models={}
rep={}
key_id={}
for r in combinations(range(1,29),5):
    S=(0,)+r
    H,b,d=affine(S)
    if H not in models:
        key,frame=canonical_model(H)
        i=key_id.setdefault(key,len(key_id))
        models[H]=i,frame
        if i not in rep or (H[-1],H)<(rep[i][-1],rep[i]): rep[i]=H
    raw[S]=(H,b,d,models[H][0])
assert len(models)==48397 and len(raw)==98280

stand={}
for H,Z in seed.items():
    i,M=models[H]
    transported=frozenset(mob(M,z) for z in Z)
    assert i not in stand or stand[i]==transported
    stand[i]=transported
lists={}
for H,(i,M) in models.items():
    if i in stand:
        Z={mob(inverse(M),z) for z in stand[i]}
        assert None in Z and set(H)<=Z
        assert all(square(prod(z-h for h in H)) for z in Z if z is not None)
        lists[H]=tuple(-z for z in Z if z is not None)

# A normalized progression realizing all six hits must occur on its
# certified list. Check the original integer terms, not only their product.
eligible={}; large_windows={}; all_q=Counter(); maxq=0
def hits(a,q):
    return tuple(i for i in range(57) if (v:=a+q*i)>=0 and isqrt(v)**2==v)
for S,(H,b,d,i) in raw.items():
    if H not in lists: continue
    ok=[]
    for t in lists[H]:
        T=d*t-b
        a,q=T.numerator,T.denominator
        all_q[q]+=1
        maxq=max(maxq,q)
        if q>10000:
            for j in range(S[-1]-56,1):
                k=a+q*j,q
                if k not in large_windows: large_windows[k]=hits(*k)
        if all((v:=a+q*h)>=0 and isqrt(v)**2==v for h in S): ok.append((a,q))
    eligible[S]=ok

affcov=cov=possible=0
actual=set(); unresolved=Counter()
for r in combinations(range(1,29),6):
    P=(0,)+r
    anyaff=False; chosen=None; ids=set()
    for j in range(7):
        S=P[:j]+P[j+1:]
        s=S[0]
        R=tuple(h-s for h in S)
        H,b,d,i=raw[R]
        anyaff |= H in seed
        if R in eligible and chosen is None: chosen=R,s
        ids.add(i)
    affcov+=anyaff
    if chosen is None:
        unresolved.update(ids)
        continue
    cov+=1
    R,s=chosen
    valid=set()
    for a,q in eligible[R]:
        a-=q*s
        if all((v:=a+q*h)>=0 and isqrt(v)**2==v for h in P):
            valid.add((a,q))
    possible+=bool(valid)
    for a,q in valid:
        for j in range(P[-1]-56,1): actual.add((a+q*j,q))
best=max((len(hits(a,q)) for a,q in actual),default=None)
winners=[(a,q,hits(a,q)) for a,q in actual if len(hits(a,q))>12]
print("All branch configurations up to Q-projective equivalence incl. twist:",len(key_id))
print("Certified projective classes, affine sextuples, translated sextuples:",
      len(stand),len(lists),len(eligible))
print("Covered by 44 affine seeds alone; after projective transport; still unresolved:",
      affcov,cov,comb(28,6)-cov)
print("Covered patterns admitting seven normalized hits at ANY q:",possible)
print("Maximum reduced denominator across all transported finite lists:",maxq)
print("Denominators above 10000 and their occurrence counts:",sorted((q,n) for q,n in all_q.items() if q>10000))
print("All windows for those denominators, wins:",len(large_windows),
      [(a,q,h) for (a,q),h in large_windows.items() if len(h)>12])
print("Windows containing a realized covered pattern; maximum hits; wins:",len(actual),best,winners)
print("Top unresolved projective classes by distinct uncovered patterns (compact representative, coverage):")
for i,n in sorted(unresolved.items(),key=lambda z:(-z[1],rep[z[0]][-1],rep[z[0]]))[:35]:
    print(rep[i],n)
```
