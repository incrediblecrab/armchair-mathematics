```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from math import isqrt
import sympy as sp

# Target the endpoint exceptions with all mixed puncturings/shortenings of
# at most five coordinates of the extended binary Golay code. M24 is
# 5-transitive, so for each (p,s) one coordinate choice suffices.
g = 0xae3
powers = [1]
for _ in range(22):
    v = powers[-1] << 1
    powers.append(v ^ g if v & 2048 else v)
cols = [2048] + [2048 ^ v for v in powers]

def translation_array(S):
    S = sorted(set(S) - {0})
    dist = {0:0}
    queue = deque([0])
    while queue:
        v = queue.popleft()
        for z in S:
            w = v ^ z
            if w not in dist:
                dist[w] = dist[v]+1
                queue.append(w)
    layers = {}
    for v,i in dist.items():
        inward = sum(dist[v^z]+1 == i for z in S)
        outward = sum(dist[v^z] == i+1 for z in S)
        if layers.setdefault(i,(inward,outward)) != (inward,outward):
            return
    d = max(layers)
    return tuple(layers[i][1] for i in range(d)),tuple(layers[i][0] for i in range(1,d+1))

halves = defaultdict(list)
actual = defaultdict(list)
for p in range(6):
    H = {0}
    for v in cols[:p]:
        H |= {x^v for x in H}
    for s in range(6-p):
        S = sorted({min(x^v for v in H) for x in cols[p+s:]}-{0})
        name = f"extended Golay puncture {p}, shorten {s}"
        arr = translation_array(S)
        if arr is not None and len(arr[0]) >= 2:
            halves[arr].append(name)
            B,C = arr
            if all(x+y == B[0] for x,y in zip(B[1:]+(0,),C)):
                actual[arr].append(name)
        # Distance-two relation from pairs of generators. Verify the proposed
        # half from scratch even if the original translation graph is not DR.
        if p == 0:
            assert all(x & 2048 for x in S)
            arr2 = translation_array({x^y for x in S for y in S if x != y})
            if arr2 is not None and len(arr2[0]) >= 2:
                halves[arr2].append("even half: "+name)

def reconstruct(B,C):
    K=B[0]
    for k in range(2,K-B[1]+2):
        t,rem=divmod(k*(k-1),K)
        if rem or not 1<=t<=k: continue
        c=[0,1]
        for j in range(1,len(B)+1):
            a,r=divmod(t*C[j-1],c[-1])
            if r or not 1<=a<=k: break
            c.append(a)
            if j==len(B):
                if a<k: c.append(k)
                b=tuple(k-x for x in c[:-1])
                assert all(t*B[l]==b[2*l]*b[2*l+1] for l in range(len(B)))
                if len(b)>=5: yield b,tuple(c[1:]),t
                break
            if a==k: break
            z,r=divmod(t*B[j],k-a)
            if r or not 1<=z<k: break
            c.append(k-z)

def half_cosines(B,C):
    X=sp.symbols('X')
    a=[B[0]-b-c for b,c in zip(B+(0,),(0,)+C)]
    P,T=sp.Poly(1,X),sp.Poly(X-a[0],X)
    for j in range(1,len(B)+1):
        P,T=T,sp.Poly(X-a[j],X)*T-C[j-1]*B[j-1]*P
    roots=sorted(T.ground_roots(),reverse=True)
    assert len(roots)==len(B)+1 and all(z.is_Integer for z in roots)
    eta=int(roots[1])
    w=[F(1),F(eta,B[0])]
    for j in range(1,len(B)):
        w.append(((eta-a[j])*w[j]-C[j-1]*w[j-1])/B[j])
    assert (eta-a[-1])*w[-1] == C[-1]*w[-2]
    return eta,w

def exact_sign(a,b,M):
    if not b or not a or (a>0)==(b>0):
        z=a if a else b
    else:
        z=(a*a-M*b*b)*(1 if a>0 else -1)
    return int(z>0)-int(z<0)

summary=Counter()
for (B,C),names in halves.items():
    for b,c,t in reconstruct(B,C):
        eta,w=half_cosines(B,C)
        M=b[0]+t*eta
        k,d=b[0],len(b)
        cc=(0,)+c
        bb=b+(0,)
        u=[]
        for i in range(d+1):
            j=i//2
            if i%2==0:
                u.append((w[j],F(0)))
            else:
                z=cc[i]*w[j]+(bb[i]*w[j+1] if bb[i] else 0)
                u.append((F(0),F(z,M)))
        # Each pair represents a+b*sqrt(M); verify the full paper recurrence.
        for i,(a,h) in enumerate(u):
            v=u[i-1] if i else (0,0)
            z=u[i+1] if i<d else (0,0)
            L=(M*h-cc[i]*v[0]-bb[i]*z[0],a-cc[i]*v[1]-bb[i]*z[1])
            assert exact_sign(*L,M)==0
        def D(i,j):
            a,h=u[i]; A,H=u[j]
            return i*i*(1-A)-j*j*(1-a),j*j*h-i*i*H
        ep=d-1 if exact_sign(*D(d-1,d),M)>0 else d
        interior=list(range(d//2+1,d-1))
        sig=[(i,exact_sign(*D(i,d-1),M),exact_sign(*D(i,d),M)) for i in interior]
        summary.update((s,t) for i,s,t in sig)
        print("half",names[0],"parent",(k,d),"realization",actual.get((b,c),[]),
              "theta^2",M,"endpoint",ep,"interior",sig)
        if ep!=d or any(s==t==1 for i,s,t in sig):
            print("  b,c",b,c)
            n=isqrt(M)
            if n*n==M:
                uq=[a+h*n for a,h in u]
                R=[F(i*i)*(1-uq[1])/(1-uq[i]) for i in range(d//2+1,d+1)]
                print("  cosines",','.join(map(str,uq)),"scores",','.join(map(str,R)))
                for i in interior:
                    print("  exact D",i,*[sum(z*v for z,v in zip(D(i,j),(1,n))) for j in (d-1,d)])
print("distinct Golay-derived half inputs",len(halves),"comparison signs",dict(summary))

# Certify the high-scoring realized case from the broad screen. Vertices
# are the 32- and 33-subsets of [65]; edges mean inclusion. Counting the
# one-element moves toward a fixed 32-subset gives c_i=ceil(i/2).
r=32
k=r+1
d=2*r+1
c=[(i+1)//2 for i in range(d+1)]
b=[k-z for z in c]
u=[F(1),F(r,k)]
for i in range(1,d):
    u.append((r*u[i]-c[i]*u[i-1])/b[i])
assert r*u[-1]==c[-1]*u[-2] and all(x>y for x,y in zip(u,u[1:]))
assert sum(u[i]*u[i+1]<0 for i in range(d))==1 and all(u)
R=[F(i*i)*(1-u[1])/(1-u[i]) if i else F(0) for i in range(d+1)]
print("J(65,32) incidence: R63,R64,R65",*R[-3:],"ratio",R[63]/R[65],
      "D(63,64),D(63,65)",*[63**2*(1-u[j])-j*j*(1-u[63]) for j in (64,65)])
```
