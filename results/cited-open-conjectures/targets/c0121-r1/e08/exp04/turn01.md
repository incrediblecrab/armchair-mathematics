```python
from itertools import product
from functools import lru_cache
from collections import defaultdict
from math import comb, prod
import numpy as np

T = ((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
routes = ((1,4),(4,7),(1,7))
factors = routes + ((7,10),(1,10),(1,3),(4,6),(7,9),(0,10))
mult = (1,1,4,1,2,1,1,1,1)
alpha = tuple((q,-1,-3,2,3,-8,-3,-5,-3) for q in (-3,-2,-1))
zero = (0,)*9

@lru_cache(None)
def arc(a,b):
    if b-a in (1,11):
        return {zero:1}
    if (a,b) in T:
        return {tuple(int(i==T.index((a,b))) for i in range(9)):1}
    j,(u,v) = next((j,(u,v)) for j,(u,v) in enumerate(T)
                   if a<u<b<v or u<a<v<b)
    i,k,l,h = sorted((a,b,u,v))
    out = defaultdict(int)
    for A,B in [((i,k),(l,h)),((i,h),(k,l))]:
        for x,c in arc(*A).items():
            for y,d in arc(*B).items():
                e = tuple(x[t]+y[t]-(t==j) for t in range(9))
                out[e] += c*d
    return dict(out)

polys = [arc(*ab) for ab in factors]
V = [np.array(sorted(p),dtype=np.int64) for p in polys]
A = np.array(alpha,dtype=np.int64)
print("Single-factor support sizes:", list(map(len,V)), flush=True)
print("Largest single-factor coefficients:", [max(p.values()) for p in polys], flush=True)

# Search for efficient certificates of simultaneous exposure. Every retained
# weight and its exact integer defect bounds are checked again before extraction.
rng = np.random.default_rng(69241)
batches = [np.array(list(product((-1,0,1),repeat=9)),dtype=np.int64)]
batches += [rng.integers(-k,k+1,size=(6000,9)) for k in (2,3,5,8,2,3,5,8)]
best = {}
for W in batches:
    values = [W@v.T for v in V]
    mx = [x.max(axis=1) for x in values]
    top = np.column_stack([x.argmax(axis=1) for x in values[:3]])
    gap = np.column_stack([mx[i]-np.partition(values[i],-2,axis=1)[:,-2]
                           for i in range(3)])
    budget = sum(n*h for n,h in zip(mult,mx)) - (W@A.T).min(axis=1)
    for k in np.flatnonzero(gap.min(axis=1)>0):
        v = tuple(map(int,top[k]))
        D = int(budget[k])
        g = tuple(map(int,gap[k]))
        score = ((D+g[0])*(D+g[1])*(D+g[2])*128//prod(g),
                 D//min(g),D)
        if v not in best or score < best[v][0]:
            best[v] = (score,tuple(map(int,W[k])))
print("Distinct exposed triples located:",len(best),flush=True)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def pack(x):
    return sum(int(a)*4096**i for i,a in enumerate(x))

@lru_cache(None)
def binprod(i,j):
    return [(k,comb(k,i)*comb(i,k-j)) for k in range(max(i,j),i+j+1)]

def test(key,w):
    vertices = [tuple(map(int,V[i][key[i]])) for i in range(3)]
    H = [max(dot(w,e) for e in p) for p in polys]
    for i in range(3):
        assert polys[i][vertices[i]]==1
        assert [e for e in polys[i] if dot(w,e)==H[i]]==[vertices[i]]
    target = [dot(H,mult)-dot(w,a) for a in alpha]
    D = max(target)
    assert D < 400
    unit = {0:{0:1}}
    def multiply(p,q):
        r = {}
        for u,B in p.items():
            for v,C in q.items():
                if u+v>D: continue
                E = r.setdefault(u+v,{})
                for b,s in B.items():
                    for c,t in C.items():
                        e = b+c
                        E[e] = E.get(e,0)+s*t
        return r
    Q = unit
    defects = []
    for i,(p,n) in enumerate(zip(polys,mult)):
        B = {}
        for e,c in p.items():
            B.setdefault(H[i]-dot(w,e),{})[pack(e)] = c
        for _ in range(n):
            Q = multiply(Q,B)
        if i<3:
            ve = pack(vertices[i])
            defects.append({d:{e-ve:c for e,c in row.items()}
                            for d,row in B.items() if d>0})
    aps = list(map(pack,alpha))
    coeff = [{},{},{}]
    def visit(i,B,N):
        if i<3:
            k=0
            while B:
                visit(i+1,B,N+(k,))
                B=multiply(B,defects[i])
                k+=1
        else:
            for j,(a,t) in enumerate(zip(aps,target)):
                c=0
                for d,row in B.items():
                    other=Q.get(t-d)
                    if other:
                        c+=sum(s*other.get(a-e,0) for e,s in row.items())
                if c:
                    coeff[j][N]=c
    visit(0,unit,())
    L,C,R = coeff
    assert [s[(0,0,0)] for s in coeff]==[37800,56700,56700]
    delta = defaultdict(int)
    for X,Y,sign in ((C,C,1),(L,R,-1)):
        for i,c in X.items():
            for j,d in Y.items():
                for (u,s),(v,t),(z,h) in product(*(binprod(a,b) for a,b in zip(i,j))):
                    delta[u,v,z] += sign*c*d*s*t*h
    neg = [(N,c) for N,c in delta.items() if c<0]
    return (D, [len(s) for s in coeff], sum(c>0 for c in delta.values()),
            len(neg), min(neg,key=lambda p:p[1]) if neg else None)

for idx,(key,(_,w)) in enumerate(sorted(best.items(),key=lambda z:z[1][0])[:16]):
    print("profile",idx,"v_indices",key,"w",w,
          "(budget, sizes L/C/R, positive/negative midpoint basis terms, worst negative)",
          test(key,w),flush=True)
```
