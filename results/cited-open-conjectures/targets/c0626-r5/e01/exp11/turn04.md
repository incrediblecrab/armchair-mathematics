```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import factorial, prod, comb
from time import monotonic

# Enlarge the search to arbitrary signed multiplicities, not just three
# terms per coordinate. First exhaust all projections ignoring the code.
start = monotonic()
@lru_cache(maxsize=131072)
def mul(a,b):
    if a.bit_count()>b.bit_count():
        a,b=b,a
    s=0
    while a:
        t=a&-a
        s |= b << (t.bit_length()-1)
        a-=t
    return s

def local(a,b):
    return tuple(sum(1<<l for l in {(p+n) for p in range(a+1)
                  for n in range(b+1) if (p-n)%3==r}) for r in range(3))
types=sorted((a+b,a,b) for a in range(25) for b in range(a+1) if a+b<=24)
loc={(a,b):local(a,b) for n,a,b in types}
bad=[]
def shapes(lo,left,C,A):
    if len(C)==8:
        if left==0:
            bad.append((C,A))
        return
    for j in range(lo,len(types)):
        n,a,b=types[j]
        if n*(8-len(C))>left: break
        if len(C)==7 and n!=left: continue
        B=mul(A,loc[a,b][0])
        if not (B>>12)&1:
            shapes(j,left-n,C+((a,b),),B)
shapes(0,24,(),1)
def weight(C):
    return factorial(8)//prod(factorial(n) for n in Counter(C).values()) * (
        1<<sum(a!=b for a,b in C))
print("all labelled signed projections",comb(39,15),
      "without a length 12 from word zero:",
      sum(weight(C) for C,A in bad),"unordered shapes",len(bad),flush=True)

# Tags here are s*a_i on signed coordinate s*e_i. These a_i are arbitrary:
# on word w(u) the tag is u.d, and every d occurs. A common height shift
# is immaterial for a multiple-of-three target if also applied to extras.
F=list(product(range(3),repeat=2))
U=[(1,0),(0,1),(1,1),(1,2)]
words=[tuple((u*x+v*y)%3 for x,y in U) for u,v in F]
dot=[tuple((u*x+v*y)%3 for u,v in F) for x,y in F]
extra=list(combinations_with_replacement(range(3),5))
def qs(B):
    A={(0,0)}
    for t in B: A|={(l+1,(h+t)%3) for l,h in A}
    return A
Q=list(map(qs,extra))
alls=(1<<len(Q))-1
win=[[sum(1<<j for j,E in enumerate(Q)
          if any((M>>(5-l))&1 and (t+h)%3==0 for l,t in E))
      for M in range(64)] for h in range(3)]
def cover(P):
    return win[0][(P[0]>>10)&63]|win[1][(P[1]>>10)&63]|win[2][(P[2]>>10)&63]
@lru_cache(maxsize=65536)
def pad(P):
    if any((p>>12)&1 for p in P): return True
    return any((mul(mul(P[i],P[j]),P[(-i-j)%3])>>36)&1
               for i in range(3) for j in range(i,3))

hard=[(C,A) for C,A in bad if cover((A,0,0))!=alls or not pad((A,0,0))]
hard.sort(key=lambda t:(weight(t[0]),t[0]))
print("shapes needing nonzero codewords for linear-in-sign tags",len(hard),
      "labelled projections represented",sum(weight(C) for C,A in hard),flush=True)

# Four antipodal coordinate pairs. Negate the sign convention at the second
# coordinate so both local factors now require the SAME r=u.z. Signs will
# range independently. PGL(2,3)=S4 permutes the four lines arbitrarily,
# and the sign choices absorb changes of line representatives. Thus it
# suffices to enumerate unordered pairings of each unordered shape.
@lru_cache(None)
def pairings(C):
    if not C: return ((),)
    out=set()
    for i in range(1,len(C)):
        if i>1 and C[i]==C[i-1]: continue
        for tail in pairings(C[1:i]+C[i+1:]):
            out.add(tuple(sorted(((C[0],C[i]),)+tail)))
    return tuple(sorted(out))
@lru_cache(None)
def options(pair):
    (a,b),(c,d)=pair
    f=loc[a,b]; g=loc[c,d]
    return tuple(sorted({tuple(mul(f[(s*r)%3],g[(t*r)%3]) for r in range(3))
                         for s,t in product((1,-1),repeat=2)}))
@lru_cache(maxsize=65536)
def half(f,g,i):
    return tuple(mul(f[w[i]],g[w[i+1]]) for w in words)
@lru_cache(maxsize=32768)
def decision(ws):
    Pset=set()
    for hs in dot:
        P=[0,0,0]
        for h,v in zip(hs,ws): P[h]|=v
        Pset.add(tuple(P))
    uncovered=sum((alls^cover(P)).bit_count() for P in Pset)
    nopad=sum(not pad(P) for P in Pset)
    return uncovered,nopad
scans=done=projgap=0
gapshapes=set()
hist=Counter()
failing=None
for C,A in hard:
    if monotonic()-start>235: break
    for scheme in pairings(C):
        O=[options(p) for p in scheme]
        left={half(a,b,0) for a,b in product(O[0],O[1])}
        right={half(a,b,2) for a,b in product(O[2],O[3])}
        for L,R in product(sorted(left),sorted(right)):
            ws=tuple(mul(a,b) for a,b in zip(L,R))
            scans+=1
            if not any((v>>12)&1 for v in ws):
                projgap+=1
                gapshapes.add(C)
            misses,nopad=decision(ws)
            hist[bool(misses),bool(nopad)]+=1
            if (misses or nopad) and failing is None:
                failing=(C,scheme,L,R,ws,misses,nopad)
    done+=1
print("completed hard shapes",done,"/",len(hard),"orientation/profile tests",scans,
      "histogram (any m=1 failure, any missing 3-block padding)",dict(hist))
print("projected length-12 gaps among scans",projgap,"on shapes",len(gapshapes))
print("first gap shapes",sorted(gapshapes)[:8])
print("first failed test (if any)",failing,"elapsed",round(monotonic()-start,1))
```
