```python
from pathlib import Path
import tempfile

run = Path(tempfile.mkdtemp(prefix="g2_corank8_", dir=".")).resolve()
source = r'''
from functools import lru_cache

I = (1,0,0,1)
S = (-1,0,3,1)
T = (1,1,0,-1)
R = (1,0,-3,-1)
roots = ((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))

def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def mv(A,x,y):
    a,b,c,d=A
    return a*x+b*y,c*x+d*y

def row(n,A):
    x,y=n
    a,b,c,d=A
    return x*a+y*c,x*b+y*d

M=[I]
for A in M:
    for B in (S,T):
        C=mul(A,B)
        if C not in M:
            M.append(C)
assert len(M)==12
prod=[[M.index(mul(A,B)) for B in M] for A in M]
inv=[r.index(0) for r in prod]
rho=[mv(A,1,1) for A in M]
f=[(int(u<0),int(v<0)) for u,v in rho]
lin=[prod[p][h] for p in range(12) for h in range(12)]
gens=((0,1,M.index(R)),(0,0,M.index(S)),(0,0,M.index(T)))

def ordinary(s,a,b):
    p,h=divmod(s,12)
    i,j=f[h]
    x,y=mv(M[p],a+i,b+j)
    return x,y,lin[s]

def param(g):
    x,y,k=g
    u,v=rho[k]
    X,Y=12*x+u,12*y+v
    for p in range(12):
        A=M[inv[p]]
        c,d=mv(A,X,Y)
        if c>0 and d>0:
            a,b=mv(A,x,y)
            h=prod[inv[p]][k]
            i,j=f[h]
            assert a>=i and b>=j
            return 12*p+h,a-i,b-j
    raise AssertionError(g)

def length(g):
    x,y,k=g
    u,v=rho[k]
    return sum(abs((i*(12*x+u)+j*(12*y+v))//12) for i,j in roots)

L=[length(ordinary(s,0,0)) for s in range(144)]
for s in range(144):
    for a,b in ((0,0),(0,4),(3,0),(7,8)):
        g=ordinary(s,a,b)
        assert param(g)==(s,a,b) and length(g)==L[s]+10*a+6*b

normal={}
for k,(a,b,c,d) in enumerate(M):
    if a*d-b*c==-1:
        n=(a+1,b) if (a+1,b)!=(0,0) else (c,d+1)
        assert n!=(0,0) and row(n,M[k])==n
        normal[k]=n
assert len(normal)==6

# A box endpoint of -1 denotes an unbounded upper endpoint.
def guards(A,B,C,l,m):
    # Solve A*a+B*b=C with a>=l,b>=m.
    if not A and not B:
        if not C:
            yield l,-1,m,-1
    elif not B:
        if C%A==0 and C//A>=l:
            yield C//A,C//A,m,-1
    elif not A:
        if C%B==0 and C//B>=m:
            yield l,-1,C//B,C//B
    else:
        assert A*B>0,(A,B,C)
        if A<0:
            A,B,C=-A,-B,-C
        for a in range(l,(C-B*m)//A+1):
            t=C-A*a
            if t%B==0:
                yield a,a,t//B,t//B

def make_rules():
    D={k:[[] for _ in range(144)] for k in (1,3,5,7)}
    for s in range(144):
        p,h=divmod(s,12)
        for t in range(144):
            P,H=divmod(t,12)
            r=prod[lin[t]][inv[lin[s]]]
            if r not in normal:
                continue
            n=normal[r]
            u,v=row(n,M[p])
            U,V=row(n,M[P])
            # n annihilates the translation of an affine reflection with
            # linear part r. This is sufficient: G2 coroots are primitive.
            C0=u*f[h][0]+v*f[h][1]-U*f[H][0]-V*f[H][1]
            for k in D:
                bound=3*((12+k)//2)+1
                gap=L[s]-L[t]-k
                for i in range(-bound,bound+1):
                    if (gap-10*i)%6:
                        continue
                    j=(gap-10*i)//6
                    if abs(j)>bound:
                        continue
                    for box in guards(U-u,V-v,C0-U*i-V*j,max(0,-i),max(0,-j)):
                        D[k][s].append((t,i,j,*box))
    return D

def make_caps(D):
    caps=[[(0,0)]*144]
    for depth in range(1,9):
        cs=[]
        for s in range(144):
            A=B=0
            for k in D:
                if k>depth:
                    continue
                prev=caps[depth-k]
                for t,i,j,l,u,m,v in D[k][s]:
                    a,b=prev[t]
                    A=max(A,u+1 if u!=-1 else max(l,a-i))
                    B=max(B,v+1 if v!=-1 else max(m,b-j))
            cs.append((A,B))
        caps.append(cs)
    return caps

def reflected(g,h):
    x,y,k=g
    X,Y,K=h
    r=prod[K][inv[k]]
    n=normal.get(r)
    return n is not None and n[0]*(X-x)+n[1]*(Y-y)==0
'''
(run/"g2.py").write_text(source)
import sys, pickle
sys.path.insert(0,str(run))
import g2
D=g2.make_rules()
caps=g2.make_caps(D)
print("workspace",run)
print("rule boxes", {k:sum(map(len,D[k])) for k in D})
regions=[sum((a+1)*(b+1) for a,b in cs) for cs in caps]
print("regions at depths 0..8",regions)
print("maximum depth-eight caps",tuple(map(max,zip(*caps[8]))))
print("greatest representative length",max(g2.L[s]+10*a+6*b for s,(a,b) in enumerate(caps[8])))
with (run/"rules_caps.pkl").open("xb") as out:
    pickle.dump((D,caps),out)
assert regions[:8]==[144,972,2098,3527,5193,7108,9276,11732],regions
```
