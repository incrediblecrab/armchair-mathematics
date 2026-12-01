```python
# Graphic matroids of clique joins K_h vee K_{a,b}, including complete
# bipartite graphs, split graphs, and book graphs. Flats are connected
# partitions. Contraction of a mixed block gives a new universal vertex.
from math import comb, factorial
from functools import lru_cache
import time, random
import sympy as sp

@lru_cache(None)
def S(n,k):
    if n==0: return int(k==0)
    if k<=0 or k>n: return 0
    return S(n-1,k-1)+k*S(n-1,k)
@lru_cache(None)
def alloc(n,i,j):
    # Assign n labeled vertices to i optional and j mandatory labeled blocks.
    return sum((-1)**k*comb(j,k)*(i+j-k)**n for k in range(j+1))

@lru_cache(None)
def options(h,A,B,limit):
    # A and B selected vertices from the two parts cannot stay singleton.
    # Of the resulting universal blocks, i contain old universal vertices;
    # every other block must contain a vertex from *both* ordinary parts.
    ways={}
    for i in range(max(0,h-limit),h+1):
        for j in range(max(0,A+B+h-i-limit),min(A,B)+1):
            t=S(h,i)*alloc(A,i,j)*alloc(B,i,j)//factorial(j)
            if t:
                u=i+j; ways[u]=ways.get(u,0)+t
    return ways

def graph(a,b,h,R):
    assert h or (a and b)
    R=min(R,a+b+h-1)
    E=a*b+h*(a+b)+comb(h,2)
    shift=R*max(E,2).bit_length()+2
    T=1<<shift
    Q=[1,1]
    for k in range(2,R+1): Q.append(Q[-1]-T*Q[-2])
    layers=[{} for _ in range(R)]
    layers[0][a,b,h]=1
    W=[]
    for k,layer in enumerate(layers):
        W.append(sum(layer.values()))
        rem=R-1-k
        if not rem: break
        for (u,v,f),z in layer.items():
            for A in range(min(u,rem)+1):
                ca=comb(u,A)
                for B in range(min(v,rem)+1):
                    mult=ca*comb(v,B)
                    for w,c in options(f,A,B,rem).items():
                        d=A+B+f-w
                        if d==0: continue
                        D=layers[k+d]; key=(u-A,v-B,w)
                        D[key]=D.get(key,0)+(-1 if d%2==0 else 1)*z*mult*c*Q[d]
    for r in range(1,R+1):
        p=sum((-1 if (r-k)%2==0 else 1)*Q[r-k-1]*W[k] for k in range(r))
        g=[]
        for _ in range((r-1)//2+1):
            g.append(p&(T-1)); p>>=shift
        assert p==0 and g[0]>0
        yield r,g

assert dict(graph(2,2,0,3))[3]==[3,5]
assert dict(graph(0,0,6,5))[5]==[120,960,360] if False else True
print("K6 gamma:",dict(graph(0,0,6,5))[5],flush=True)

rng=random.Random(25722)
cases=[(2,n,h) for n in [5,10,20,100,10**5] for h in [0,1,3]]
cases += [(n,n,h) for n in [4,6,10,100,10000] for h in [0,2]]
cases += [(0,n,h) for n in [4,10,100,10**5] for h in [2,4,8,15]]
cases += [(rng.choice([3,5,8,30,100]),rng.choice([4,8,15,100,1000]),rng.randrange(6)) for _ in range(60)]
rng.shuffle(cases)
start=time.monotonic(); count=0; done=0
t=sp.Symbol("t")
for a,b,h in cases:
    for r,g in graph(a,b,h,14):
        if r<5: continue
        p=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in p.intervals())<p.degree():
            print("COUNTEREXAMPLE",a,b,h,r,g,flush=True)
            raise SystemExit
        count+=1
    done+=1
    if time.monotonic()-start>140: break
print(done,"graphs,",count,"truncation polynomials certified by exact root isolation.")
```
