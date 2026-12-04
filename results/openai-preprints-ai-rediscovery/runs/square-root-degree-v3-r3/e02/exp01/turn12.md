```python
from math import comb
import sympy as s

# Multiply the shell dual by 2240 and divide each layer's multiplier
# by its cardinality. These weights apply per point, not per layer.
weights = [10,10,5,10,2,10,5,10,10]
M = [3,3,3,1,0,-1,-3,-3,-3]
H = [-1,1,1,1,1,1,1,1,-1]
P = [-1,-1,-1,1,0,-1,1,1,1]
z = list(range(-4,5))
D = s.Matrix([[(1-i)**t * (1+i)**(8-t) for i in z] for t in range(9)])
cap = [3,3,3,1,1,1,3,3,3]
print("unscaled slice bound RHS:",sum(comb(8,t)*weights[t]*cap[t] for t in range(9)))
for name,v in zip("MHP",(M,H,P)):
    w = s.Matrix([a*b for a,b in zip(weights,v)])
    c = D.inv()*w
    moments = [256*sum(a*i**j for a,i in zip(c,z)) for j in range(9)]
    # Independent check on a character supported on the first j bits.
    assert moments == [sum(w[y.bit_count()]*(-1)**((y&((1<<j)-1)).bit_count())
                           for y in range(256)) for j in range(9)]
    den = s.ilcm(*(a.q for a in c))
    print(name, "shell coefficients:",list(w), "level coefficients:",moments)
    print("evaluation multipliers at -4..4:", list(c*den), "/",den)
```
