```python
import itertools as it
import math
from fractions import Fraction as Fr
from collections import Counter
import numpy as np

C = np.array([[-1,1,4],[4,-1,1],[1,4,-1]],dtype=np.int64)
K = np.array([[-3,5,17],[17,-3,5],[5,17,-3]],dtype=np.int64)
vs = [v for v in it.product(range(-3,4),repeat=3)
      if v>(0,0,0) and sum(x*x for x in v)<=14]
G = np.array([v for v in vs if v[0]%2==v[1]%2==v[2]%2])
F = np.array([v for v in vs if sum(v)%2==0])

def rot(q):
    s,x,y,z = q
    return np.array([[s*s+x*x-y*y-z*z,2*(x*y-s*z),2*(x*z+s*y)],
                     [2*(x*y+s*z),s*s-x*x+y*y-z*z,2*(y*z-s*x)],
                     [2*(x*z-s*y),2*(y*z+s*x),s*s-x*x-y*y+z*z]])

def lengths(A,d,H):
    X = (H*d)@A.T
    return abs(X).sum(1), X

q0 = (28144581806390,6144481667870,6398684988115,12983185926006)
a0,b0 = Fr(5321,8474),Fr(35681,50846)
M = rot(q0)
h = sum(t*t for t in q0)
for label,A,d,H in (("G",M@C,[a0,b0,1],G),
                     ("F",M@K,[1/a0,1/b0,1],F)):
    val,X = lengths(A,np.array(d,dtype=object),H)
    m = min(val)
    print(label,"near-active contacts at best deformed endpoint:")
    for k in np.flatnonzero([t*100000 < m*100001 for t in val]):
        print(tuple(map(int,H[k])), "normalized image",
              tuple(round(float(y/m),7) for y in X[k]),
              "relative excess",float(val[k]/m-1))

def primitive(d):
    g=math.gcd(*map(int,d))
    return np.array(d,dtype=np.int64)//g

shapes = [sorted({tuple(abs(int(x)) for x in t) for t in H if all(t)})
          for H in (G,F)]
n=0
eq=Counter()
records={}
for s in range(1,11):
    for x,y,z in it.product(range(-4,5),repeat=3):
        q = s,x,y,z
        if math.gcd(*q)!=1 or (s+max(abs(x),abs(y),abs(z)))**2>2*s*s or abs(x)+abs(y)+abs(z)>s:
            continue
        h=sum(t*t for t in q)
        M=rot(q)
        A,E=M@C,M@K
        for sign in it.product([1,-1],repeat=2):
            u=np.array([1,*sign])
            for side,(H,L,op) in enumerate(((G,shapes[0],E),(F,shapes[1],A))):
                # Choose the stretches so one transformed lattice vector
                # is exactly parallel to the specified body diagonal.
                c=abs(u@op)
                if min(c)==0:
                    continue
                for mag in L:
                    l=math.lcm(*mag)
                    t=primitive(c*(l//np.array(mag)))
                    if 2*min(t)<max(t):
                        continue
                    v=primitive([t[1]*t[2],t[0]*t[2],t[0]*t[1]])
                    d,r=(t,v) if side==0 else (v,t)
                    scale=int(d[0])*int(r[0])
                    p,X=lengths(A,d,G)
                    f,Y=lengths(E,r,F)
                    P=Fr(int(min(p)),h*int(d[2]))
                    Q=Fr(int(min(f))*int(d[2]),76*h*scale)
                    score=P*Q/2
                    n+=1
                    distinct=len(set(d))==3
                    if score==3:
                        eq[side,distinct]+=1
                    cost=h+sum(map(int,d))+sum(map(int,r))
                    for key,valid in (("all",True),("distinct",distinct),
                            ("all stretches separated by >= 5%", min(abs(int(d[i])-int(d[j])) for i,j in [(0,1),(0,2),(1,2)])*20>=max(d))):
                        if valid and (key not in records or (score,-cost)>records[key][:2]):
                            records[key]=(score,-cost,q,Fr(int(d[0]),int(d[2])),
                                          Fr(int(d[1]),int(d[2])),P,Q,
                                          tuple(map(int,G[p.argmin()])),tuple(map(int,F[f.argmin()])),side)
                    if score>3:
                        print("VIOLATION",records,flush=True)
                        raise SystemExit
print("exact diagonal-alignment cases:",n,"equality by (side,distinct):",dict(eq))
for key,r in records.items():
    print(key,"score,-complexity,q,a,b,P,Q,z,w,side:",*(str(t) for t in r))
```
