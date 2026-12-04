```python
from math import comb
from functools import cache
from collections import Counter

def ci(*ds):
    h=(1,)
    for d in ds:
        h=tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h

def at(p,i): return p[i] if 0<=i<len(p) else 0
def ref(p,C): return tuple(n-at(p,len(C)-1-i) for i,n in enumerate(C))
def le(p,q): return all(x<=at(q,i) for i,x in enumerate(p))

@cache
def grow(i,n):
    if n==0: return 0
    if i==0: return 4
    a=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); a+=comb(k+1,j+1)
    return a-int(i>=3)

@cache
def transitions(C):
    s=len(C)-1
    return tuple(tuple(max(y for y in range(C[i+1]+1)
                      if y<=grow(i,x) and C[i]-x<=grow(s-i-1,C[i+1]-y))
               for x in range(n+1)) for i,n in enumerate(C[:-1]))

def fits(p,C):
    return le(p,C) and all(at(p,i+1)<=row[at(p,i)]
                           for i,row in enumerate(transitions(C)))

def allrows(C,lo,hi):
    def rec(p):
        i=len(p)
        if i==len(C):
            yield p
            return
        top=transitions(C)[i-1][p[-1]] if i else C[0]
        for x in range(at(lo,i), min(top,hi[i])+1):
            yield from rec(p+(x,))
    yield from rec(())

E,C,L,D=ci(3,4,4,4),ci(2,3,4,4),ci(3,4,4),ci(2,2,4,4)
five=[(1,4,10,19,16,18,16)+t+(0,0) for t in
      [(10,6,1),(11,5,1),(11,6,0),(12,4,1),(12,5,0)]]
terncap=(48,32,20,17,16,16,16)

def tern(q):
    return sum(q)<=terncap[6-at(q,2)]
ts=[q for q in allrows(L,(),L) if tern(q) and tern(ref(q,L))]
print("ternary CI-linked pairs passing ternary length caps:",len(ts),flush=True)

@cache
def linear(p):
    # Independent exhaustive enumeration; keep every order actually extendible
    # to the reverse order, not just an extremal pair.
    pairs=[]
    for a in ts:
        if a[0]!=p[0] or not le(a,p): continue
        b=tuple(at(p,i+1)-at(a,i+1) for i in range(len(L)))
        if min(b)<0 or not fits(b,L) or not tern(b) or not tern(ref(b,L)): continue
        pairs.append((a,b))
    return tuple((a,b) for a,b in pairs if any(le(b,c) and le(d,a) for c,d in pairs))

def common(p,n):
    # All n independent quadrics divisible by M implies (I:M)_1 has
    # dimension at least n. F|M is nonzero, bounding the ternary trace.
    if n>4: return False
    B=ci(*([4]*(4-n)))
    return any(le(tuple(at(p,i+1)-at(a,i+1) for i in range(len(p)-1)),B)
               and a[0]==p[0] and le(a,p)
               for a in ts)

@cache
def side(p):
    n=10-p[2]; e=p[1]
    if e<4 and not fits(p,L if e==3 else ci(*([4]*e))): return False
    if n>=2 and not fits(p,D) and not common(p,n): return False
    if n>=4 and not linear(p): return False
    # Lack of a common linear divisor already implies the 36 bound;
    # if n=4 and the bound fails, I_2=M S_1 and the colon is k.
    if n>=4 and sum(p)>36:
        if n!=4 or p[1]!=4: return False
        tr=tuple(x-int(i==1) for i,x in enumerate(p))
        if not fits(tr,L) or not tern(tr) or not tern(ref(tr,L)): return False
    return True

@cache
def possible_irred(p):
    if 10-p[2]>=4 and sum(p)>36: return False
    if p[1]<=3 and (not fits(p,ci(2,4,4)) or not tern(p)): return False
    return True

def candidates(h):
    # a_0..a_3 are fixed: J has no quadrics and its only cubic
    # is not divisible by either quadric. Hence b_0=1,b_1=4.
    lo=(1,4,9,15)
    for a in allrows(C,lo,tuple(min(x,y) for x,y in zip(C,h))):
        b=tuple(h[i+2]-at(a,i+2) for i in range(len(C)))
        if min(b)<0 or not fits(b,C): continue
        if not all(side(q) for q in (a,b,ref(a,C),ref(b,C))): continue
        yield a,b

for i,h in enumerate(five,1):
    opts=list(candidates(h))
    viable=set()
    by_mode=Counter()
    for a,b in opts:
        for c,d in opts:
            if not le(b,c) or not le(d,a): continue
            viable.add((a,b)); viable.add((c,d))
            f1=(a,ref(a,C),d,ref(d,C))
            f2=(b,ref(b,C),c,ref(c,C))
            for mode1 in ('irreducible','split'):
                for mode2 in ('irreducible','split'):
                    if (all(possible_irred(x) if mode1=='irreducible' else bool(linear(x)) for x in f1)
                        and all(possible_irred(x) if mode2=='irreducible' else bool(linear(x)) for x in f2)):
                        by_mode[mode1,mode2]+=1
    print("full",i,"orders",len(opts),"orders with a partner",len(viable),
          "ordered pairs by original factor types",dict(by_mode),flush=True)
    for a,b in sorted(viable):
        print("  a,b:",a,b,"forced common-linear-divisor side lengths:",
              [sum(q) for q in (a,b,ref(a,C),ref(b,C)) if 10-q[2]>=4 and sum(q)>36])
```
