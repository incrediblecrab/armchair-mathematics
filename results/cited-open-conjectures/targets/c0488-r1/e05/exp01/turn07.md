```python
from functools import cache
from itertools import product
from math import comb

N = 9
ZERO = (0,) * N
H, K, T = (3,3,3,3), (2,3,3,3), (3,3,3)

def pad(h):
    return tuple(h) + (0,) * (N-len(h))

@cache
def ci(t):
    p = [1]
    for d in t:
        q = [0] * (len(p)+d-1)
        for i,x in enumerate(p):
            for j in range(d):
                q[i+j] += x
        p = q
    return tuple(p)

@cache
def mac(x,i):
    m = 0
    for j in range(i,0,-1):
        if not x:
            break
        k = j
        while comb(k+1,j) <= x:
            k += 1
        x -= comb(k,j)
        m += comb(k+1,j+1)
    return m

def le(u,v):
    return all(x<=y for x,y in zip(u,v))

@cache
def test(h,t,depth):
    if min(h)<0 or not le(h,pad(ci(t))):
        return False
    if h==ZERO:
        return True
    if h[0]!=1 or any(h[i+1]>mac(h[i],i)-int(i>=2 and h[i]>0)
                       for i in range(1,N-1)):
        return False
    if not depth:
        return True
    p=ci(t)
    dual=pad(tuple(x-y for x,y in zip(p,reversed(h[:len(p)]))))
    if not test(dual,t,depth-1):
        return False
    e=h[1]
    choices=[(3,)*e]
    if h[2]<comb(e+1,2):
        choices.append((2,)+(3,)*(e-1))
    return all(test(h,s,depth-1) for s in choices if s!=t)

# Generate every vector of length 35 within the coefficient bounds,
# without relying on a previously generated list or on a tail cap.
def roots(prefix=(),remaining=35):
    i=len(prefix)
    if i==N:
        if remaining==0:
            yield prefix
        return
    if remaining>sum(ci(H)[i:]) or (i==5 and remaining<5):
        return
    for x in range(min(remaining,ci(H)[i])+1):
        yield from roots(prefix+(x,),remaining-x)

A=sorted(a for a in roots() if sum(a[:5])<=30 and test(a,H,3))
P=sorted(pad(x) for x in product(*(range(v+1) for v in ci(T)))
         if test(pad(x),T,3))
print("Independent full enumeration: A vectors =",len(A),
      "; ternary vectors including zero =",len(P))
print("Columns: (a2..a6), forward, reverse, g<=b, additionally c<=e")
survivors=[]
bad_degrees={}
for a in A:
    forward=[]; reverse=[]
    for p in P:
        d=tuple(x-y for x,y in zip(a,p))
        if not d[0] and min(d)>=0:
            c=pad(d[1:])
            if le(c,a) and test(c,K,3):
                forward.append((p,c))
        e=tuple(x-(p[i-2] if i>=2 else 0) for i,x in enumerate(a))
        if test(e,K,3):
            reverse.append((p,e))
    compatible=[(b,c,g,e) for b,c in forward for g,e in reverse if le(g,b)]
    both=[row for row in compatible if le(row[1],row[3])]
    survivors.extend((a,)+row for row in both)
    for b,c,g,e in compatible:
        if not le(c,e):
            i=next(i for i in range(N) if c[i]>e[i])
            key=(i,c[i],e[i])
            bad_degrees[key]=bad_degrees.get(key,0)+1
    print(a[2:7],len(forward),len(reverse),len(compatible),len(both))
print("First failed inequality (degree,c_i,e_i): count",sorted(bad_degrees.items()))
print("Surviving tuples (a,b,c,g,e):")
for row in survivors:
    print(row)

# Audit the only remaining A without assuming a geometric quadric
# exclusion for Y. If two independent quadrics are coprime, extend
# them by two cubics. Otherwise all quadrics have a common linear
# factor L (height one). Their cofactors give n independent linear
# forms in (I:L), hence length A <= 3^3 + 3^(4-n).
last=sorted({row[0] for row in survivors})
for a in last:
    n=10-a[2]
    two=pad(ci((2,2,3,3)))
    defects=[(i,x,t) for i,(x,t) in enumerate(zip(a,two)) if x>t]
    print("Other A:",a,"quadrics",n,
          "coprime pair impossible at (i,a_i,CI_i)",defects,
          "common-factor length bound",27+3**(4-n))
    assert defects and 27+3**(4-n)<sum(a)

omega=sorted((x for x in product(range(4),repeat=5)
              if sum(x)==3 and 3 not in x[1:4]),reverse=True)[5]
print("omega'_6",omega,"H'_6",sum(x*3**(3-i) for i,x in enumerate(omega[:4])))
print("CI length, CI through degree 3, maximum h_Z(3), forced residual tail:",
      sum(ci(H)),sum(ci(H)[:4]),comb(7,3)-9,sum(ci(H)[:4])-(comb(7,3)-9))
assert all(a[3]<=10 for a in A)
```
