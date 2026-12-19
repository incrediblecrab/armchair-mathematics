```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement

# Seek a suffix certificate valid for EVERY prefix, not just reachable examples.
# Use p=x-1 and retain monomials p^a y^b z^c with 2a+b+c <= H.
# All transfers have nonnegative integer entries and never decrease this weight.
@cache
def T1(s,H):
    a,b,c = s
    out = Counter()
    def put(i,j,k,m):
        if m and 2*i+j+k <= H:
            out[i,j,k] += m
    put(a-1,b+1,c+1,a)
    put(a,b-1,c+1,b)
    put(a+1,b-1,c+1,b)
    put(a,b+1,c-1,c)
    put(a+1,b+1,c-1,c)
    put(a,b+1,c,1)
    return tuple(out.items())

@cache
def transfer(s,r,H):
    if r==1:
        return T1(s,H)
    a,b,c = s
    out = Counter()
    for v,m in T1(s,H):
        for u,h in T1(v,H):
            out[u] += m*h
    def put(i,j,k,m):
        if m and 2*i+j+k <= H:
            out[i,j,k] += m
    # 2T2 = T1^2 + K + xz + y^2, K=sum D^2(v) partial_v.
    for j,k in ((b+2,c),(b,c+2)):
        put(a-1,j,k,a)
        put(a,j,k,a)
    for i,m in enumerate((1,2,1)):
        put(a+i,b,c,m*(b+c))
    put(a,b,c+2,b)
    put(a,b+2,c,c)
    put(a,b,c+1,1)
    put(a+1,b,c+1,1)
    put(a,b+2,c,1)
    return tuple(out.items())

def bez(f,g):
    d=len(f)-1
    B=[0]*(d*d)
    for i in range(1,d+1):
        for j in range(i):
            v=f[i]*g[j]-f[j]*g[i]
            for k in range(i-j):
                B[(i-1-k)*d+j+k] += v
    return tuple(B)

def inertia_test(B,d):
    # Return -1 for not PSD, 0 for singular PSD, 1 for PD.
    v=list(B)
    singular=False
    while d:
        h=v[0]
        if h<0 or (h==0 and any(v[1:d])):
            return -1
        if h==0:
            singular=True
            v=[v[i*d+j] for i in range(1,d) for j in range(1,d)]
        else:
            v=[h*v[i*d+j]-v[i*d]*v[j] for i in range(1,d) for j in range(1,d)]
        d-=1
    return int(not singular)

def experiment(d,e):
    # e = final N mod 2. At i=floor(N/2)-d, the desired nonroot
    # y,z total degrees are H for E and H-1 for O, including their y^e.
    H=2*d+2*e
    states=tuple((a,b,c) for a in range(H//2+1)
                 for b in range(H-2*a+1) for c in range(H-2*a-b+1))
    widx={s:j for j,s in enumerate(states)}
    maps={r:[[(widx[u],m) for u,m in transfer(s,r,H)] for s in states]
          for r in (1,2)}
    zrow=(0,)*(2*d+2)
    base=[]
    for a,b,c in states:
        v=list(zrow)
        if a==0 and b%2==e and b//2<=d:
            if b+c==H: v[b//2]=1
            if b+c==H-1: v[d+1+b//2]=1
        base.append(tuple(v))

    def prepend(A,r):
        out=[]
        for targets in maps[r]:
            v=list(zrow)
            for u,m in targets:
                for j,q in enumerate(A[u]):
                    v[j]+=m*q
            out.append(tuple(v))
        return out

    def certificate(A,L):
        ep=(e-L)%2
        # A nonempty prefix always has the tree root->1 with every other
        # node a child of 1, so its coefficient on this state is positive.
        anchor=(0,ep,1-ep)
        pairs=[]
        for s,v in zip(states,A):
            if s[1]%2==ep and any(v):
                pairs.append((s,v[:d+1],v[d+1:]))
        diag={}
        for s,f,g in pairs:
            B=bez(f,g)
            sg=inertia_test(B,d)
            if sg<0:
                return "bad diagonal",(s,f,g,B)
            diag[s]=sg
        for (s,f,g),(u,h,k) in combinations_with_replacement(pairs,2):
            if s==u:
                continue
            B=tuple(x+y for x,y in zip(bez(f,k),bez(h,g)))
            if inertia_test(B,d)<0:
                return "bad mixed",(s,u,f,g,h,k,B)
        if diag.get(anchor,0)!=1:
            return "PSD only",anchor
        return "certified",None

    layers=[{():base}]
    first={}
    for L in range(1,10):
        cur={}
        tally=Counter()
        for r in (1,2):
            if r>L: continue
            for w,A in layers[L-r].items():
                u=(r,)+w
                C=prepend(A,r)
                cur[u]=C
                status,detail=certificate(C,L)
                tally[status]+=1
                first.setdefault(status,(u,detail))
        layers.append(cur)
        if L>=2: layers[L-2]={}
        print("d,e,L",d,e,L,dict(tally),flush=True)
    for rword in ((1,),(2,),(1,2),(2,1),(1,1,2,2)):
        A=base
        milestones={}
        L=0
        for j in range(32):
            r=rword[j%len(rword)]
            L+=r
            A=prepend(A,r)
            if j in (7,11,15,23,31):
                status,detail=certificate(A,L)
                milestones[L]=status
                if j==31 and status.startswith("bad"):
                    first.setdefault("long "+status,(rword,L,detail))
        print("period prepended",rword,"size:status",milestones,flush=True)
    print("first examples d,e",d,e,first,flush=True)

for d in (2,3):
    for e in (0,1):
        experiment(d,e)
```
