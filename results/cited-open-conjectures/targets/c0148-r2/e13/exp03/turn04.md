```python
import sympy as s
from itertools import combinations

a, H = s.symbols("a H", integer=True)
q, X, Y = s.symbols("q X Y")  # X=q^a, Y=q^H
h = a + H
lam = (a-1, 2, 1)

def power(t):
    t = s.expand(t)
    return X**t.coeff(a) * Y**t.coeff(H) * q**t.subs({a:0, H:0})

def br(t):
    return (1-power(t))/(1-q)

def reduce(x):
    return s.factor(s.cancel(x))

def corner(r, i):
    # Full principal specialization ratio, including q^(n(nu')-n(r')).
    L = [v+2-j for j,v in enumerate(r)]
    z = power(1-r[i]) * br(L[i])/br(h+i+1-r[i])
    for j in range(3):
        if j != i:
            sign = 1 if i < j else -1
            delta = sign*(L[i]-L[j])
            z *= br(delta-sign)/br(delta)
    return reduce(z)

def drop(r,i):
    return tuple(v-int(i==j) for j,v in enumerate(r))

R = [corner(lam,i) for i in range(3)]
def twice(i,j):
    return reduce(R[i]*corner(drop(lam,i),j))

pairs = list(combinations(range(3),2))
assert all(reduce(twice(i,j)-twice(j,i)) == 0 for i,j in pairs)
u1 = power(a)*br(a)*br(H)*br(2)/(br(a+2)*br(a-1)*br(h+1))
u2 = power(2*a-1)*br(2)*br(H)*br(H+1)/(br(a+2)*br(a-1)*br(h)*br(h+1))
pieces = [1] + [reduce(-u1*br(h)*r) for r in R]
pieces += [reduce(u2*q*br(h)*br(h-1)/br(2)*twice(0,0))]
pieces += [reduce(u2*br(h)**2*twice(i,j)) for i,j in pairs]
ratio = reduce(s.together(sum(pieces)))
print("Exact f/(U0 B0), a>=5, X=q^a, Y=q^H:", ratio, flush=True)

guess = br(2)*br(3)*br(a+1)*br(a+2*H+2)**2 / (
    br(H+2)*br(H+3)*br(a+2)*br(h+1)*br(h+2))
delta = reduce(ratio-guess)
print("Difference from direct q-integer lift of signed mass ratio:", delta, flush=True)
for aa,HH in [(5,1),(8,2),(12,4)]:
    test = reduce(ratio.subs({X:q**aa,Y:q**HH}))
    print("a,H =", (aa,HH), "exact signed ratio =", test)
```
