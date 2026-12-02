```python
import sympy as S
q,x,s,n,L,I,m = S.symbols("q x s n L I m")
C = [(-1)**j * sum(x**i for i in range(j+1)) for j in range(6)]
A = [(-x)**j for j in range(6)]
D = {}
for k in range(1,4):
    for d in range(3):
        r = k+d
        z = C[r]  # the separate bottom flat, D[bottom,bottom]=1
        for j in range(1,k+1):
            for e in range(d+1):
                if (j,e)==(k,d):
                    continue
                f = D[j,e]
                if j<k:
                    if j==1:
                        f *= s if k==2 else n
                    else:
                        f = L*f.subs(s,0) + I*f.coeff(s,1)
                mult = (q+1 if (d,e)==(2,1) else 1)*q**(j*(d-e))
                z += mult*f*C[r-j-e]
        D[k,d] = -S.expand(z)

H = A[5] + D[3,2]
for j in range(1,4):
    for e in range(3):
        if (j,e)==(3,2):
            continue
        f = D[j,e]
        if j==1:
            f *= n
        elif j==2:
            f = L*f.subs(s,0) + I*f.coeff(s,1)
        H += (q+1 if e==1 else 1)*q**(j*(2-e))*f*A[5-j-e]
H = S.Poly(H,x)
a = H.nth(0)
b = S.expand(H.nth(1)-4*a)
c = S.expand(H.nth(2)-6*a-2*b)
assert H.as_expr().expand()==S.expand(a*(1+x)**4+b*x*(1+x)**2+c*x**2)

def row(f):
    return [S.factor(v) for v in (f.subs({n:0,L:0,I:0}),*(f.coeff(u) for u in (n,L,I)))]
for name,f in zip(("a","b","c","4G(-q/2)"),(a,b,c,S.expand(4*a-2*q*b+q*q*c))):
    print(name,"[1,n,L,I]:",row(f))
slab = {n:m*q,L:q*q+m,I:m*q*(q+1)}
print("slab:",[S.factor(f.subs(slab)) for f in (a,b,c)])
print("slab 4G(-q/2):",S.factor((4*a-2*q*b+q*q*c).subs(slab)))
for Q,N,lines,inc in [(2,3,3,6),(2,4,6,12),(3,9,12,36),(5,5,10,20),(25,25,30,150)]:
    subs={q:Q,n:N,L:lines,I:inc}
    v=[int(f.subs(subs)) for f in (a,b,c)]
    print((Q,N,lines,inc),v,"disc",v[1]**2-4*v[0]*v[2],"4G(-q/2)",4*v[0]-2*Q*v[1]+Q*Q*v[2])
```
