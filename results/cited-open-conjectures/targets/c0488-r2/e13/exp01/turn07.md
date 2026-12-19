```python
from math import comb
from functools import cache
from collections import Counter

def ci(*ds):
    h=(1,)
    for d in ds:
        h=tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h

@cache
def grow(i,n):
    if not n: return 0
    if not i: return 4
    a=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); a+=comb(k+1,j+1)
    return a-int(i>=3)

def profiles(C,initial=(),caps=None):
    s=len(C)-1
    def rec(p):
        i=len(p)
        if i>s:
            yield p
            return
        top=C[i] if not i else min(C[i],grow(i-1,p[-1]))
        if caps and i in caps: top=min(top,caps[i])
        for x in range(top+1):
            if i<len(initial) and initial[i]!=x: continue
            if i and C[i-1]-p[-1]>grow(s-i,C[i]-x): continue
            yield from rec(p+(x,))
    yield from rec(())

L=ci(3,4,4)
caps=(48,32,20,17,16,16,16)
def tern(p): return sum(p)<=caps[6-p[2]]
def ref(p,C): return tuple(n-x for n,x in zip(C,reversed(p)))

ternary=[p for p in profiles(L) if tern(p) and tern(ref(p,L))]
print("ternary pairs",len(ternary))
print("large ternary traces, grouped by (length,h4):",
      sorted(Counter((sum(p),p[4]) for p in ternary if sum(p)>=43).items()))

# In each step take a remaining factor maximizing the current trace length.
# The resulting lengths decrease weakly, even for repeated linear factors.
# The initial Hilbert entries of each row must reach the CI cap to give
# (1,4,10,19) for four factors, or (1,4,10) for three factors.
def sorted_bound(n,budget):
    data=[sorted({(sum(p),p[n-i]) for p in ternary if p[:n-i]==L[:n-i]})
          for i in range(n)]
    @cache
    def best(i,prev,rem):
        if i==n: return (0,())
        opts=[]
        for length,cost in data[i]:
            if length<=prev and cost<=rem:
                val,path=best(i+1,length,rem-cost)
                if val>=0: opts.append((length+val,((length,cost),)+path))
        return max(opts,default=(-1,()))
    return best(0,48,budget)

print("four split factors, h_J(4)<=16, length bound:",sorted_bound(4,16))
print("three split factors, h_(J:M)(3)<=6, length bound:",sorted_bound(3,6))

# If I=(J:Qi) has four quadrics with a common divisor M and e=4,
# I_2=M*S_1, so length(I+(M) quotient)=length(R/I)-1.
# Its quotient map from R/(J+(M)) forces that plane trace to have length
# >=43. Thus the original plane colon has h_3=16-10=6 and length >=53.
C=ci(3,3,4,4)
rows=list(profiles(C,initial=(1,4,10),caps={3:6}))
mx=max(map(sum,rows))
print("ignoring split factors, coprime cubic CI colon cap:",mx,
      "maximizers:",[p for p in rows if sum(p)==mx])
```
