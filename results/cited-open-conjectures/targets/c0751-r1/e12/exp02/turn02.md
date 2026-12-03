```python
from itertools import combinations
from collections import defaultdict
import sympy as sp

# For s²=2 mod p, take u=(r+t)/s, v=(r-t)/s.
# Then sr=u+v, st=u-v, su=r+t, sv=r-t. Verify the exceptional
# parallelism in the basis cos(sr), cot(r)sin(sr), without reduction.
x,y,u,v = sp.symbols("x y u v", nonzero=True)
def sn(x): return (x-1/x)/(2*sp.I)
def cs(x): return (x+1/x)/2
def ct(x): return cs(x)/sn(x)
def row(x,y,u,v):
    return cs(u*v)-cs(u/v), ct(x)*sn(u*v)-ct(y)*sn(u/v)
a,b = row(x,y,u,v)
d,e = row(u,v,x,y)
print("Laurent determinant numerator after cancellation:", sp.cancel(a*e-b*d))

p,c,s,h,k = 79,1,9,8,10
I = sorted({i*i%p for i in range(p)})
R = [r for r in range(1,(p+1)//2) if (c+r)%p in I and (c-r)%p in I]
def rep(a): return min(a%p, -a%p)
def mate(rt):
    r,t=rt
    return tuple(sorted(rep(n*pow(s,-1,p)) for n in (r+t,r-t)))
pairs=set(combinations(R,2))
doubles=sorted((rt,mate(rt)) for rt in pairs if rt<mate(rt) and mate(rt) in pairs)
print("c=1 radii:",R,"exceptional double ties:",doubles)

# A split-prime certificate: unequal reduced scalar products are unequal
# over the reals. The upper bound comes from the forced collisions.
q=1+4*p*((10**7+4*p-1)//(4*p))
while not sp.isprime(q): q+=4*p
g=int(sp.primitive_root(q))
w,im=pow(g,(q-1)//p,q),pow(g,(q-1)//4,q)
def sin(j): return (pow(w,j%p,q)-pow(w,-j%p,q))*pow(2*im,-1,q)%q
def cos(j): return (pow(w,j%p,q)+pow(w,-j%p,q))*pow(2,-1,q)%q
def L(m,r): return sin(m*r)*pow(sin(r),-1,q)%q
(r,t),(v0,w0)=doubles[0]
A=(L(k,r)-L(k,t))%q
B=(L(h,t)-L(h,r))%q
def slope(r): return (A*L(h,r)+B*L(k,r))%q
def height(i): return (A*sin(h*(i-c))+B*sin(k*(i-c)))%q
groups=defaultdict(list)
for j in R: groups[slope(j)].append(j)
print("q, image(zeta), image(i), image(A), image(B):",q,w,im,A,B)
print("slope groups at c=1:",sorted(groups.values()))
assert groups[slope(r)]==[r,t] and groups[slope(v0)]==[v0,w0]
for j in (r, next(j for j in R if len(groups[slope(j)])==1)):
    for M in range(1,100):
        levels=defaultdict(list)
        for i in I:
            val=(M*cos(i-c)-slope(j)*sin(i-c)+height(i))%q
            levels[val].append(i)
        if len(levels)==len(I)-len(groups[slope(j)]): break
    else: raise AssertionError("no separating M found")
    print("radius, radial coefficient, exact m, nonsingleton levels mod q:",
          j,M,len(levels),sorted((z,ij) for z,ij in levels.items() if len(ij)>1))
```
