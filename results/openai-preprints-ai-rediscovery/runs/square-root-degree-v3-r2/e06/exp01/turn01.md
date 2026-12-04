```python
from fractions import Fraction as Q
from math import comb
from itertools import product

# Integer homogeneous numerator in the Bernstein variable z; represent H=N/D
# with D=c*(1+z)^n.  Start at H=(1-z)/(2*(1+z)).
import sympy as sp
z = sp.symbols('z')
Z = sp.Poly(z, z, domain='ZZ')
one = Z**0
def maj(m):
    # Ordinary polynomial for the expected majority of m iid signs.
    t = sp.symbols('t')
    h = sum(comb(m,j)*(1-t)**j*(1+t)**(m-j) *
            (1 if 2*j < m else -1) for j in range(m+1))
    return [int(sp.expand(h).coeff(t,i)) for i in range(m+1)], 2**m
gates = {'Q': ([0,17,0,-18,0,9],8), '3': maj(3), '5': maj(5)}
def coeffs(word):
    N,D,c,n = one-Z, 2*(one+Z), 2,1
    for s in word:
        a,k = gates[s]
        m=len(a)-1
        N,D,c,n = sum((v*(N**i)*(D**(m-i)) for i,v in enumerate(a) if v),0*Z), k*(D**m),k*c**m,n*m
    return [Q(int(N.nth(i)), c*comb(n,i)) for i in range(n+1)]
for size in [1,2,3]:
    for word in product(gates, repeat=size):
        b=coeffs(word)
        j=max(range(len(b)),key=lambda i: abs(b[i]))
        print(''.join(word),len(b)-1,j,round(float(abs(b[j])),9),'over 1?',abs(b[j])>1,
              'exact first half:'+str(b[:(len(b)+1)//2]) if size==1 else '')
gates['T']=([0,5,0,-20,0,16],1)
print('T_5:',coeffs('T'))
```
