```python
from collections import defaultdict, deque
from fractions import Fraction
from itertools import product
from math import gcd, lcm
import networkx as nx

# Each ambient row is (element order, centralizer order, cyclic
# normalizer order, number of ordinary classes of generators).
HS = [(1,44352000,44352000,1),(2,2880,2880,1),(2,7680,7680,1),
      (3,360,720,1),(4,64,128,1),(4,256,512,1),(4,3840,7680,1),
      (5,25,100,1),(5,300,1200,1),(5,500,2000,1),(6,24,48,1),
      (6,36,72,1),(7,7,42,1),(8,16,64,1),(8,16,64,1),(8,16,64,1),
      (10,20,80,1),(10,20,80,1),(11,11,55,2),(12,12,48,1),
      (15,15,120,1),(20,20,80,2)]
M22 = [(1,443520,443520,1),(2,384,384,1),(3,36,72,1),
       (4,16,32,1),(4,32,64,1),(5,5,20,1),(6,12,24,1),
       (7,7,21,2),(8,8,32,1),(11,11,55,2)]
# Recover the ordinary centralizers from the measured rational masses only
# where needed. For M22, order 3 has mass 12320, hence centralizer 36.
# Order 4 has two ordinary classes and order 8 has one.
def phi(d):
    return sum(gcd(i,d)==1 for i in range(1,d+1))
def check_rows(R):
    N=R[0][1]
    for d,c,no,s in R:
        assert N%no==0 and no%c==0 and phi(d)*c==s*no
    assert sum(N//c*s for d,c,no,s in R)==N
check_rows(HS)
check_rows(M22)

def table(p):
    return p+bytes(range(len(p),256))
def inverse(p):
    q=bytearray(len(p))
    for i,j in enumerate(p):
        q[j]=i
    return bytes(q)
def cycles(p):
    seen=bytearray(len(p))
    out=[]
    for j in range(len(p)):
        if not seen[j]:
            c=[]
            while not seen[j]:
                c.append(j)
                seen[j]=1
                j=p[j]
            out.append(c)
    return out
def power(cs,e):
    y=bytearray(sum(map(len,cs)))
    for c in cs:
        d=len(c)
        for j,i in enumerate(c):
            y[i]=c[(j+e)%d]
    return bytes(y)
def rational_table(gs,N):
    n=len(gs[0])
    I=bytes(range(n))
    tabs=[table(g) for g in gs]
    ig=[inverse(g) for g in gs]
    remaining={I}
    q=deque([I])
    while q:
        p=q.popleft()
        for tg in tabs:
            v=p.translate(tg)
            if v not in remaining:
                remaining.add(v)
                q.append(v)
        assert len(remaining)<=N
    assert len(remaining)==N,(len(remaining),N)
    # One conjugacy search per ordinary class, then join exactly those
    # ordinary classes containing generators of the same cyclic subgroup.
    idx={}
    cls=[]
    while remaining:
        x=remaining.pop()
        j=len(cls)
        q.append(x)
        idx[x]=j
        size=0
        while q:
            p=q.popleft()
            tp=table(p)
            size+=1
            for h,tg in zip(ig,tabs):
                y=h.translate(tp).translate(tg)
                if y in remaining:
                    remaining.remove(y)
                    idx[y]=j
                    q.append(y)
        cls.append((x,size))
    used=set()
    R=[]
    for j,(x,size) in enumerate(cls):
        if j in used:
            continue
        cs=cycles(x)
        d=lcm(*map(len,cs))
        B={idx[power(cs,e)] for e in range(1,d+1) if gcd(e,d)==1}
        assert j in B and not B&used and all(cls[k][1]==size for k in B)
        used.update(B)
        c=N//size
        R.append((d,c,c*phi(d)//len(B),len(B)))
    R.sort()
    check_rows(R)
    return R

# Construct GF(p^2) = GF(p)[a]/(a^2 - v*a - u).
def quadratic(p,u,v):
    q=p*p
    add=[[((i%p+j%p)%p)+p*((i//p+j//p)%p) for j in range(q)] for i in range(q)]
    mul=[[((i%p*(j%p)+u*(i//p)*(j//p))%p)+
          p*((i%p*(j//p)+(i//p)*(j%p)+v*(i//p)*(j//p))%p)
          for j in range(q)] for i in range(q)]
    def pw(x,n):
        y=1
        for _ in range(n%(q-1)):
            y=mul[y][x]
        return y if x or n==0 else 0
    neg=[r.index(0) for r in add]
    rec=[None]+[r.index(1) for r in mul[1:]]
    conj=[pw(x,p) for x in range(q)]
    prim=next(x for x in range(1,q) if len({pw(x,i) for i in range(q-1)})==q-1)
    def canon(w):
        a=rec[next(x for x in w if x)]
        return tuple(mul[a][x] for x in w)
    lines=[(1,i,j) for i in range(q) for j in range(q)]+[(0,1,j) for j in range(q)]+[(0,0,1)]
    return add,mul,neg,rec,conj,prim,pw,canon,lines

def unitary5():
    A,M,neg,rec,F,t,pw,canon,lines=quadratic(5,2,0)
    lines=[(x,y,z) for x,y,z in lines if
           A[A[M[F[x]][z]][M[F[y]][y]]][M[F[z]][x]]==0]
    assert len(lines)==126
    ix={v:i for i,v in enumerate(lines)}
    def perm(fun):
        g=bytes(ix[canon(fun(*w))] for w in lines)
        assert len(set(g))==len(g)
        return g
    gs=[]
    for a in (1,5):
        b=M[neg[M[a][F[a]]]][rec[2]]
        gs.append(perm(lambda x,y,z:(A[A[x][M[neg[F[a]]][y]]][M[b][z]],
                                    A[y][M[a][z]],z)))
    gs.append(perm(lambda x,y,z:(M[t][x],M[pw(t,4)][y],M[pw(t,-5)][z])))
    gs.append(perm(lambda x,y,z:(z,neg[y],x)))
    outer=perm(lambda x,y,z:(F[x],F[y],F[z]))
    return gs,outer

def linear4():
    A,M,neg,rec,F,t,pw,canon,lines=quadratic(2,1,1)
    ix={v:i for i,v in enumerate(lines)}
    # Points followed by covectors. Transpose-inverse interchanges the
    # two halves and makes all three outer involution types accessible.
    gs=[]
    for i,j,a in [(0,1,1),(1,2,1),(2,0,t),(2,0,1)]:
        def trans(v,i,j):
            w=list(v)
            w[i]=A[w[i]][M[a][w[j]]]
            return ix[canon(w)]
        gs.append(bytes([trans(v,i,j) for v in lines]+[21+trans(v,j,i) for v in lines]))
    f=bytes([k+ix[tuple(F[x] for x in v)] for k in (0,21) for v in lines])
    g=bytes(list(range(21,42))+list(range(21)))
    return gs,f,g

def alternating(n):
    gs=[]
    for j in range(2,n):
        x=bytearray(range(n))
        x[0],x[1],x[j]=1,j,0
        gs.append(bytes(x))
    return gs
def symmetric(n):
    return [bytes(list(range(1,n))+[0]),bytes([1,0]+list(range(2,n)))]

def sieve(label,R,H):
    N=R[0][1]
    h=H[0][1]
    assert N%h==0
    masses=[N//c*s for d,c,no,s in R]
    B=nx.Graph()
    possible=set()
    for i,(d,c,no,s) in enumerate(R):
        for j,(e,b,nh,z) in enumerate(H):
            if d!=e or no%nh or c%b or (no//c)%(nh//b):
                continue
            B.add_edge(("G",i),("H",j),weight=masses[i])
            possible.add(i)
    match=nx.max_weight_matching(B)
    covered={i for pair in match for side,i in pair if side=="G"}
    assert covered<=possible
    U=sum(masses[i] for i in covered)
    D=N-U
    forced=[i for i in range(len(R)) if i not in possible]
    print(label,"|H|",h,"index",N//h,"forced missed ids",forced,
          "forced mass",sum(masses[i] for i in forced),
          "matching lower D",D,"delta >=",Fraction(D,N),
          "margin >=",325*D-89*N,
          "EXCLUDED" if 325*D>=89*N else "REQUIRES FUSION",flush=True)

ug,outer=unitary5()
H=rational_table(ug+[outer],252000)
print("PSU3(5):2 rational rows",H,flush=True)
sieve("HS / PSU3(5):2 (both embeddings)",HS,H)

lg,f,g=linear4()
H=rational_table(lg,20160)
sieve("M22 / PSL3(4)",M22,H)
for lbl,ext in [("field",f),("graph",g),("graph-field",f.translate(table(g)))]:
    H=rational_table(lg+[ext],40320)
    print("L3(4):2",lbl,"element orders",sorted({d for d,*_ in H}),flush=True)
    sieve("HS / L3(4):2, if outer action = "+lbl,HS,H)
H=rational_table(alternating(7),2520)
sieve("M22 / A7 (either embedding)",M22,H)
H=rational_table(symmetric(8),40320)
sieve("HS / S8",HS,H)
```
