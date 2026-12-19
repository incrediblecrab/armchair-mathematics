```python
from math import comb
from sympy import GF
from sympy.polys.fields import field

K, b = field("b", GF(3))
R = b.numer.ring
h = b + 1
c = [K.one]

def coeff(j):
    lin = sum((x*(comb(10, j-i) % 3) for i,x in enumerate(c) if 0 <= j-i <= 10), K.zero)
    quad = sum((x*y for i,x in enumerate(c) for s,y in enumerate(c) if j-i-s in (0,1)), K.zero)
    return int(j == 0) + b*lin - h*quad

for j in range(1,9):
    c.append(coeff(j)/(b+2))
assert not any(coeff(j) for j in range(9))
cy = [sum((c[j]*((comb(j,i)*(-1)**(j-i)) % 3) for j in range(i,9)), K.zero) for i in range(9)]
A = [K(comb(9,i)*(-1)**i % 3) for i in range(10)]
P = [-h*x for x in cy] + [b]
rev = []
for j in range(19,0,-1):
    dst,src = (P,A) if j%2 else (A,[K.zero]+P)
    assert len(src)==len(dst) and src[-1] and dst[-1]
    w=dst[-1]/src[-1]
    rev.append(w)
    dst[:] = [x-w*y for x,y in zip(dst,src)]
    assert not dst.pop()
assert not (A[0]-1) and len(A)==1 and not P
half=rev[::-1]
word=half+[w*h if i%2 else w/h for i,w in enumerate(half)]
assert len(word)==38 and all(word)

S=R.one
factors=set()
def coeffs(f):
    return tuple(int(f.get((i,),0))%3 for i in range(f.degree()+1))
for w in word:
    S=S.lcm(w.denom).monic()
    for f in (w.numer,w.denom):
        factors.update(coeffs(g.monic()) for g,e in f.factor_list()[1])
print("F3(b) exceptional irreducibles, coefficients low first:",sorted(factors))
print("total degree of distinct exceptional factors:",sum(len(f)-1 for f in factors))
print("half as (numerator,denominator), low first, monic denominator:")
for w in half:
    lc=w.denom.LC
    print((coeffs(w.numer.quo_ground(lc)),coeffs(w.denom.monic())))
print("common denominator degree:",S.degree(),flush=True)

# With colors over denominator S, coordinate i has denominator S^weight[i].
# Thus an equation-(1) replay needs only polynomial numerators, with no division.
letters=[w.numer*S.exquo(w.denom) for w in word]
for k in (33,34):
    weight=[1,2]+[0]*(k-1)
    for i in range(2,k+1):
        weight[i]=1+weight[i-2]
    assert weight[1]==weight[2]
    L,Rt=[R.zero]*(k+1),[R.zero]*(k+1)
    seen=[set(),set()]
    for t,x in enumerate(letters):
        s=t%2
        m,f=(Rt,L) if s else (L,Rt)
        m[0]=m[0]+x
        for i in range(2,k+1):
            rhs=Rt[0]*L[i-2] if i%4>=2 else L[0]*Rt[i-2]
            m[i]=rhs-f[i]
            if i==2 and not s:
                L[1]=L[2]
        assert L[1]==L[2] and not Rt[1]
        assert all(L[i]+Rt[i]==(Rt[0]*L[i-2] if i%4>=2 else L[0]*Rt[i-2]) for i in range(2,k+1))
        seen[s].add(tuple(tuple(sorted(v.items())) for v in m))
    result=(not any(L) and not any(Rt),*(len(v) for v in seen))
    print("generic F3(b) replay k =",k,":",result,flush=True)
    assert result==(True,19,19)
```
