```python
from fractions import Fraction as F
from math import sqrt

def weights(h):
    w = []
    for j in range(h-1):
        q, k = j+1, 1
        while q % 3 == 0:
            q //= 3
            k *= 3
        w.append(F(1 if q % 3 == 1 else -1, 2**k))
    return w

def prod(xs):
    p = F(1)
    for x in xs:
        p *= x
    return p

# Robust obstruction: no maximal-pin or flat-leg assumption.
# d=m*h (both powers of three), W_d=I_m tensor W_h + A tensor E,
# E=|0><h-1| and ||A||=2^-h if m>=3. Exact trace moments force
# max supp(v)<min supp(u). Remove the single h-block containing that cut.
# The complete suffix/prefix blocks occupy fractions q,p with p+q<=1.
# Compress u,v against the respective flat unit vectors f,g on those blocks.
# Each discarded pin contribution is <=1/sqrt(m). After choosing phases,
# the real sum of the two new normalized residue pins is consequently
# >= (delta-1/sqrt(m))*(1/sqrt(p)+1/sqrt(q))
# >= 2*sqrt(2)*(delta-1/sqrt(m)). Compressed legs U,V have norm <=1.
#
# For L=-W_h^5/b_5, test X=|g><f| tensor L against the FULL commutator.
# The two boundary terms each have trace norm <=2^-h, since ||L||=1.
# Hence |V* L U| <= 2^(1-h)||B||. Use the PSD form
# G=[[I,L*],[L,I]] on z=(U,V), so z*Gz <=2+2^(2-h)||B||.
# For b=(normalized residue-1 indicator, normalized residue-0 indicator),
# solve Gy=b explicitly. Both b entries on each matched pair are sqrt(3/h);
# G on that pair is [[1,a],[a,1]], so each becomes sqrt(3/h)/(1+a).
# Other pairs where G is singular have b=0 on both sites. Then
# |b*z|^2 <= (y*Gy)(z*Gz), with y*Gy=2(1-(3/h)sum a/(1+a)).
for h in (9,27,81,243):
    w = weights(h)
    b5 = prod(w[:5])
    entries = [-prod(w[j:j+5])/b5 for j in range(h-5)]
    assert max(map(abs,entries)) == 1
    a = entries[1::3]
    assert len(a) == h//3-2
    assert a[::3] == [F(1,4)]*(h//9)
    assert all(x == -y and abs(x) <= F(1,256) for x,y in zip(a[1::3],a[2::3]))
    gain = F(3,h)*sum(x/(1+x) for x in a)
    gain_floor = F(1,3)*(F(1,5)-F(2,65535))
    assert gain >= gain_floor
    print("h", h, "inverse-form gain", float(gain),
          "limiting pin ceiling from this form", sqrt(float((1-gain)/2)))
cap2 = (1-gain_floor)/2
print("Uniform boundedness with d=m*h and both m,h -> infinity forces delta^2 <=",
      cap2, "i.e. delta <=",sqrt(float(cap2)))
```

