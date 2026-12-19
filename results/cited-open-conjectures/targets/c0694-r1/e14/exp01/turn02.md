```python
from fractions import Fraction as F
from math import isqrt, lcm
from sympy import Matrix

q = 2016
types = [(), (3,), (2,2), (5,), (4,2), (3,3), (7,), (3,2,2)]
G = [
    [1,1,1,1], [-60,276,-1344,83328], [-918,-1422,1008,1906128],
    [-4824,-8856,96768,182988288], [38772,-540,-241920,6747693120],
    [-18612,-1140,739200,2998974720], [48672,-56160,-9504000,447275658240],
    [155412,-55260,-866880,130455400320],
]
assert all((g[3]-g[2])%q == 0 for g in G)
old = [F(1514831,1605632), F(808277,14450688), F(1,8192)]

def weights(c):
    b = (-F(83328,q) + 60*(1-F(1,q)) + 1284*c)/336
    return [1-F(1,q)-b-c,b,c]

def scan(w):
    den = lcm(*(a.denominator for a in w))
    A,B,C = [int(a*den) for a in w]
    cap = den*q//4
    bx,by,bz = [isqrt(cap//t) for t in (A,B,C)]
    minima = {}
    for x in range(-bx,bx+1):
        for y in range(-by+(x+by)%168,by+1,168):
            z0 = x+6*((y-x)//168)
            for z in range(-bz+(z0+bz)%324,bz+1,324):
                cost = A*x*x+B*y*y+C*z*z
                r = z%q
                if r and cost <= cap and (r not in minima or cost<minima[r][0]):
                    minima[r] = (cost,(x,y,z))
    cuts = [(r,t,F(den*r*(q-r)-q*v,den)) for r,(v,t) in minima.items()
            if den*r*(q-r)>q*v]
    tight = sorted(r for r,(v,t) in minima.items() if den*r*(q-r)==q*v)
    return cuts,tight

cuts,tight = scan(old)
assert len(cuts)==284
print("old tight",tight)
for c in [F(1,1024),F(1,512),F(1,384),F(1,320),F(1,256)]:
    w = weights(c)
    assert sum(w)==1-F(1,q)
    assert all(sum(x*y for x,y in zip(w,g))+F(g[-1],q)==0 for g in G[1:3])
    v,t = scan(w)
    print("square",c,"violating residues",len(v),"tight",t,"weights",w)

# Produce short class coefficients for the particularly simple theta=(0,0,324).
# Reduce one known solution modulo the full integer kernel of the three theta columns.
def bez(a,b):
    if a and b%a==0:
        return abs(a), (1 if a>0 else -1), 0
    s,t,u,v=1,0,0,1
    while b:
        h=a//b
        a,b,s,u,t,v=b,a-h*b,u,s-h*u,v,t-h*v
    return (a,s,t) if a>0 else (-a,-s,-t)

def kernels(m):
    T=[g[:3]+[int(i==j) for j in range(m)] for i,g in enumerate(G[:m])]
    for k in range(3):
        j=next(j for j in range(k,m) if T[j][k])
        T[k],T[j]=T[j],T[k]
        for j in range(k+1,m):
            a,b=T[k][k],T[j][k]
            if not b:
                continue
            d,u,v=bez(a,b)
            p,h=T[k],T[j]
            T[k]=[u*x+v*y for x,y in zip(p,h)]
            T[j]=[-(b//d)*x+(a//d)*y for x,y in zip(p,h)]
    assert not any(any(t[:3]) for t in T[3:])
    return [t[3:] for t in T[3:]]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def reduce_coeff(coeff,K,scale):
    L=Matrix([[x*y for x,y in zip(v,scale)] for v in K]).lll().tolist()
    star=[]
    for v in L:
        h=list(map(F,v))
        for t in star:
            a=dot(v,t)/dot(t,t)
            h=[x-a*y for x,y in zip(h,t)]
        star.append(h)
    h=[x*y for x,y in zip(coeff,scale)]
    for v,t in reversed(list(zip(L,star))):
        a=round(dot(h,t)/dot(t,t))
        h=[x-a*y for x,y in zip(h,v)]
    assert all(x%y==0 for x,y in zip(h,scale))
    return [int(x//y) for x,y in zip(h,scale)]

short = []
for m in (6,7,8):
    K=kernels(m)
    base=[11053380,12344,12344,-354,0,37,0,0][:m]
    assert [dot(base,c) for c in zip(*[g[:3] for g in G[:m]])]==[0,0,324]
    for scale in ([1]*m,[1]+[4]*(m-1),[1]+[16]*(m-1)):
        coeff=reduce_coeff(base,K,scale)
        x,y,z,k=[dot(coeff,c) for c in zip(*G[:m])]
        assert (x,y,z,k%q)==(0,0,324,324)
        short.append((max(map(abs,coeff)),sum(map(abs,coeff)),coeff,k))
_,_,a,k=min(short)
print("short exact cut",[(t,v) for t,v in zip(types,a) if v],"k",k,"r",k%q)
rhs=324*(q-324)
print("old LHS",q*old[2]*324**2,"RHS",rhs,"gap",rhs-q*old[2]*324**2,
      "necessary square weight on old face",F(rhs,q*324**2))
```

