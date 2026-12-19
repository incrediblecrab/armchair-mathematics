```python
from itertools import combinations as C, permutations, product
from fractions import Fraction as Q
from collections import Counter
import numpy as np

E=list(C(range(4),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
stars=[[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs=[[0,5],[1,4],[2,3]]
A=np.array([[-int(i==j) for j in range(6)] for i in range(6)]+
           [[int(i in G) for i in range(6)] for G in stars+pairs],dtype=int)
b=np.array([0]*6+[1]*7)
verts=set()
for ids in C(range(13),6):
    M=A[list(ids)]
    d=abs(round(np.linalg.det(M)))
    if not d: continue
    y=np.rint(d*np.linalg.solve(M,b[list(ids)])).astype(int)
    assert np.all(M@y==d*b[list(ids)])
    if np.all(A@y<=d*b): verts.add(tuple(Q(int(t),d) for t in y))
V=sorted(verts)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
norm=[dot(v,v) for v in V]
support=[max(dot(v,z) for z in V) for v in V]
print("inner profile vertices by (norm squared,max dot):",sorted(Counter(zip(norm,support)).items()))
print("norm-one vertices:",[tuple(map(str,v)) for v,n in zip(V,norm) if n==1])

# A wrong sign must be in at least one of the following fixed-width strips.
# For x/h=sum lambda_v v, the exact identity is
# 2P/h=sum lambda_v (h-x.v-B_v)+2m/h,
# B_v=1+2m-(1+2*lin).v. Consequently h-x.v < B_v for some v.
acts=[]
for pi in permutations(range(4)):
    for t in range(4):
        rows=[]
        for i,e in enumerate(E):
            j=E.index(tuple(sorted(pi[u] for u in e)))
            flip=F[j].index(tuple(sorted(pi[q]^t for q in F[i][0])))
            rows.append((j,flip))
        acts.append(rows)
def image(s,act):
    out=[None]*6
    for v,(j,f) in zip(s,act): out[j]=v[::-1] if f else v
    return tuple(out)
seen=set(); scores=Counter()
for s in product([(0,0),(0,1),(1,0),(1,1),(2,0),(0,2)],repeat=6):
    if s in seen: continue
    seen.update(image(s,act) for act in acts)
    k=[[s[i][int(q not in F[i][0])] for q in range(4)] for i in range(6)]
    T=[(p,q) for p,q in product(range(4),repeat=2) if all(k[i][q]==2 for i in stars[p])]
    O=[f for f in E if all(k[i][f[0]]==2 for i in range(6) if f in F[i])]
    for bits in product(range(2),repeat=len(T)):
        tr=[u for u,b in zip(T,bits) if b]
        for o in [None]+O:
            l=[-int(2 in v) for v in s]
            for p,q in tr:
                for i in stars[p]: l[i]+=1
            if o:
                for i in range(6):
                    if o in F[i]: l[i]+=1
            scores[tuple(l),len(tr)+int(o is not None)]+=1
bounds=Counter()
isowidth=Counter()
for (l,m),count in scores.items():
    finite=0
    for v,su in zip(V,support):
        B=1+2*m-dot([1+2*u for u in l],v)
        if su==1:
            if B>0: isowidth[sum(z>0 for z in v),B]+=count
        elif B>0:
            limit=B/(1-su)
            finite=max(finite,(limit.numerator-1)//limit.denominator)
    bounds[finite]+=count
print("distinct scores",len(scores),"branches",sum(scores.values()))
print("finite-strip h upper bounds by branch:",sorted(bounds.items()))
print("isotropic strict strip widths by (#nonzero coordinates,B):",sorted(isowidth.items()))
```

