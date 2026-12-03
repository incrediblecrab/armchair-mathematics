```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from fractions import Fraction
from random import Random

T=((0,2),(2,4),(4,6),(6,8),(8,10),(0,10),(0,4),(4,8),(0,8))
E=T+((0,1),)
edges=set(E)|{tuple(sorted((i,(i+1)%12))) for i in range(12)}
D=[[0]*10 for _ in E]
for i,j,k in combinations(range(12),3):
    s=((i,j),(j,k),(i,k))
    if all(t in edges for t in s):
        for x,y in zip(s,s[1:]+s[:1]):
            if x in E and y in E:
                ix,iy=E.index(x),E.index(y)
                D[ix][iy]+=1
                D[iy][ix]-=1
assert [sum(d[:9]) for d in D]==[0]*9+[-1]
S=[('','1','16','167','1267'),('','3','37','378','3478'),
   ('','5','58','568','0568'),('','6','06','67','067','267','0267'),
   ('','7','27','78','278','478','2478'),('','8','48','68','468','068','0468')]
S=[[tuple(int(str(i) in t) for i in range(9)) for t in s] for s in S]
def base(P): return (0,-P[0],0,-P[1],0,-P[2],-P[3],-P[4],-P[5],P[2]+P[3]+P[5])
def alpha(P,H):
    return tuple(b+sum(v*u for v,u in zip(d,H)) for b,d in zip(base(P),D))
@lru_cache(maxsize=65536)
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def feasible(P,H):
    l=H[1:6:2]; e=H[:6:2]; h=H[6:]
    if any(not (0<=l[i]<=P[i] and 0<=e[i]<=h[i]) for i in range(3)): return False
    u=[min(h[i],l[i]+P[i+3],P[i+3]+h[i]-e[i]) for i in range(3)]
    return all(h[i]<=u[i-1]+u[i] for i in range(3))
def coeff(P,H):
    l=H[1:6:2]; e=H[:6:2]; h=H[6:]; W=[]
    for i in range(3):
        b=P[3+i]
        W.append([(s,v) for s in range(min(l[i]+b,h[i])+1)
                  if (v:=sum(C(l[i],j)*C(b,s-j)*C(h[i]-j,e[i])
                             for j in range(max(0,s-b),min(s,l[i],h[i]-e[i])+1)))])
    total=0
    for s,x in W[0]:
        A=[(t,y*c) for t,y in W[1] if (c:=C(s,h[1]-t))]
        B=[(u,z*c) for u,z in W[2] if (c:=C(u,h[0]-s))]
        total+=x*sum(y*sum(z*C(t,h[2]-u) for u,z in B) for t,y in A)
    return total*prod(C(P[i],l[i]) for i in range(3))
def fullrow(P,H):
    cap=tuple(sum(n*max(v[i] for v in s) for n,s in zip(P,S)) for i in range(9))
    low=max(-x for x in H); high=min(c-x for c,x in zip(cap,H))
    hit=[]; vals=[]
    for t in range(high,low-1,-1):
        v=tuple(x+t for x in H)
        if feasible(P,v):
            hit.append(base(P)[-1]-v[0])
            vals.append(coeff(P,v))
    assert hit and hit==list(range(hit[0],hit[-1]+1)) and all(vals)
    return hit[0],tuple(vals)

# Test the kernel and every height coefficient against direct convolution at (1,...,1).
A={(0,)*9:1}
for s in S:
    R=Counter()
    for u,n in A.items():
        for v in s:
            R[tuple(x+y for x,y in zip(u,v))]+=n
    A=R
P=(1,)*6
assert all(feasible(P,H) and coeff(P,H)==v for H,v in A.items())
rows={}
for H,v in A.items():
    al=alpha(P,H)
    rows.setdefault(al[:9],{})[al[9]]=v
for al,R in rows.items():
    a,b=min(R),max(R)
    assert len(R)==b-a+1 and all(R[q]**2>=R[q-1]*R[q+1] for q in range(a+1,b))
print("independent all-six degree-6 check:",len(A),"coefficients;",len(rows),"rows",flush=True)

rng=Random(836032)
def sample(P,method):
    choices=[]
    if method=="interior":
        for n,s in zip(P,S):
            choices.append(rng.choices(range(len(s)),k=n))
    else:
        # Construct the exact double-face height at a random point on the row.
        t=rng.randrange(min(P[0],P[1],P[2],P[4],P[3]+P[5])+1)
        w=rng.randint(max(0,t-P[5]),min(t,P[3]))
        choices=[[j]*k+[i]*(n-k) for n,k,(i,j) in
                 zip(P,(t,t,t,w,t,t-w),((0,1),(0,1),(0,1),(0,2),(0,6),(2,6)))]
        for _ in range(rng.randint(1,8)):
            f=rng.randrange(6)
            choices[f][rng.randrange(P[f])]=rng.randrange(len(S[f]))
    return tuple(sum(S[j][k][i] for j,ch in enumerate(choices) for k in ch) for i in range(9))
for m,per in ((1,160),(2,160),(4,128),(8,64)):
    P=tuple(m*v for v in (2,3,4,5,6,7))
    for method in ("interior","near-face"):
        used=set(); best=None; ntests=0; widths=Counter()
        for _ in range(per):
            H=sample(P,method)
            key=alpha(P,H)[:9]
            if key in used: continue
            used.add(key)
            q,R=fullrow(P,H)
            widths[len(R)]+=1
            for j in range(1,len(R)-1):
                n,d=R[j]**2,R[j-1]*R[j+1]
                if n<d: raise SystemExit(("LC failure",P,key,q,R,j+q))
                ntests+=1
                if best is None or n*best[1]<best[0]*d: best=n,d,key,q,R,j
        print("P",P,method,"distinct rows",len(used),"interior inequalities",ntests,
              "widths",sorted(widths.items()),flush=True)
        if best:
            n,d,key,q,R,j=best
            print("least ratio",Fraction(n,d),"alpha",key,"q-range",(q,q+len(R)-1),
                  "center",q+j,"row" if m==1 else "local triple",R if m==1 else R[j-1:j+2],flush=True)
```
