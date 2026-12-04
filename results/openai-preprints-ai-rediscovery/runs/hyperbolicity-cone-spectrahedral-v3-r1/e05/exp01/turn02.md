```python
import itertools as it
import sympy as s

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
bases = set(map(frozenset,it.combinations(range(8),4))) - bad
f = s.symbols('f0:4')
a,b,c = s.symbols('a b c')
y = (a,b,c,-a-b-c)
S,u,v = a+b,a-b,c-y[3]
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
B = s.diag(*f[:3]) + f[3]*s.ones(3)
e3 = sum(s.prod(t) for t in it.combinations(f,3))
assert s.expand(B.det()-e3)==0
for i,j in it.combinations(range(4),2):
    H = pairs[i]+pairs[j]
    if frozenset(H) not in bad:
        continue
    O = tuple(k for k in range(8) if k not in H)
    if (i,j)==(0,1):
        T = s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,u,v]])
        G = s.eye(4)
    else:
        T = s.Matrix([[S,v,0,0,0,0],[0,0,S,0,0,0],[0,0,0,u,S,v]])
        G = s.diag(3,1,4,4,1,3)/4
    Z = E.T*s.diag(s.Rational(1,2),s.Rational(1,2),s.Rational(1,4))*T
    W = Z[:3,:]-s.ones(3,1)*Z[3,:]
    numerator = 0
    for k,l in it.combinations(range(4),2):
        rem = set(range(4))-{k,l}
        D = -sum(y[m]*y[n] for m,n in it.combinations(range(4),2)
                 if frozenset([H[h] for h in rem]+[O[m],O[n]]) in bases)
        dz = Z[k,:]-Z[l,:]
        assert s.expand((dz*G*dz.T)[0]-D)==0
        numerator += D*s.prod(f[h] for h in rem)
    assert s.expand((W.T*B.adjugate()*W*G).trace()-numerator)==0
    print('H =',H,'distance and common inverse-pencil identities exact; feature dimension',G.rows)
```
