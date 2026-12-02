```python
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
import sympy as sp

cat = {}
def add(name, B, C):
    B, C = tuple(B), tuple(C)
    if len(B) < 2:
        return
    assert len(B) == len(C) and C[0] == 1 and min(B+C) > 0, (name,B,C)
    n = 1
    for b,c in zip(B,C):
        n,r = divmod(n*b,c)
        assert not r, (name,B,C)
    cat.setdefault((B,C),name)

def half(name,B,C):
    c = (0,)+tuple(C)
    h = len(B)//2
    if h < 2:
        return
    x = [B[2*j]*B[2*j+1] for j in range(h)]
    y = [c[2*j]*c[2*j-1] for j in range(1,h+1)]
    assert all(v%c[2]==0 for v in x+y), name
    add(name,[v//c[2] for v in x],[v//c[2] for v in y])

def srg(name,v,k,l,m):
    assert k*(k-l-1)==(v-k-1)*m, (name,v,k,l,m)
    for label,K,L,M in [(name,k,l,m),("complement "+name,v-1-k,v-2-2*k+m,v-2*k+l)]:
        if M>0 and K-L-1>0:
            add(label,(K,K-L-1),(1,M))

def qint(i,q):
    return (q**i-1)//(q-1)

for n in range(5,101):
    h=n//2
    add(f"cycle {n}",[2]+[1]*(h-1),[1]*(h-1)+[1 if n%2 else 2])
for n in range(4,65):
    h=n//2
    add(f"halved cube {n}",[comb(n-2*i,2) for i in range(h)],
        [comb(2*i,2) for i in range(1,h+1)])
    B=list(range(n,n-h,-1))
    C=list(range(1,h+1))
    if n%2==0:
        C[-1]=n
        half(f"halved folded cube {n}",B,C)
    add(f"folded cube {n}",B,C)

for r in range(2,33):
    for q in range(2,17):
        add(f"Hamming {r},{q}",[(r-i)*(q-1) for i in range(r)],range(1,r+1))
    for n in range(2*r,2*r+17):
        add(f"Johnson {n},{r}",[(r-i)*(n-r-i) for i in range(r)],
            [i*i for i in range(1,r+1)])
    h=r//2
    add(f"folded Johnson {r}",[(r-i)**2 for i in range(h)],
        [i*i*(2 if i==h and r%2==0 else 1) for i in range(1,h+1)])
    k=r+1
    add(f"Odd {k}",[k-(i+1)//2 for i in range(r)],[(i+1)//2 for i in range(1,r+1)])

for q in (2,3,4,5,7,8,9):
    for r in range(2,15):
        for e2 in (0,1,2,3,4):
            Q=q*q if e2%2 else q
            z=q**e2 if e2%2 else q**(e2//2)
            B=[z*Q**i*qint(r-i,Q) for i in range(r)]
            C=[qint(i,Q) for i in range(1,r+1)]
            add(f"dual polar {Q},{r},2e={e2}",B,C)
            if e2==0:
                half(f"half-spin {q},{r}",B,C)
        for t in range(5):
            n=2*r+t
            add(f"Grassmann {q},{n},{r}",
                [q**(2*i+1)*qint(r-i,q)*qint(n-r-i,q) for i in range(r)],
                [qint(i,q)**2 for i in range(1,r+1)])
            add(f"bilinear {q},{r},{r+t}",
                [(q**r-q**i)*(q**(r+t)-q**i)//(q-1) for i in range(r)],
                [q**(i-1)*qint(i,q) for i in range(1,r+1)])
        add(f"Hermitian forms {q},{r}",
            [(q**(2*r)-q**(2*i))//(q+1) for i in range(r)],
            [q**(i-1)*(q**i-(-1)**i)//(q+1) for i in range(1,r+1)])
        for n in (2*r,2*r+1):
            add(f"alternating forms {q},{n}",
                [q**(4*i)*(q**(n-2*i)-1)*(q**(n-2*i-1)-1)//(q*q-1) for i in range(r)],
                [q**(2*i-2)*(q**(2*i)-1)//(q*q-1) for i in range(1,r+1)])

pps=[q for q in range(2,129) if len(sp.factorint(q))==1]
for q in pps:
    if q%4==1:
        srg(f"Paley {q}",q,(q-1)//2,(q-5)//4,(q-1)//4)
        add(f"Paley Taylor {q}",[q,(q-1)//2,1],[1,(q-1)//2,q])
    for t in range(2,q+1):
        srg(f"affine net {q},{t}",q*q,t*(q-1),q-2+(t-1)*(t-2),t*(t-1))
    if q<=17:
        for m in range(2,7):
            n=q**m
            for sign in (-1,1):
                t=q**(m-1)+sign
                srg(f"affine polar {sign},{q},{m}",n*n,t*(n-sign),
                    sign*n+t*t-3*sign*t,t*(t-sign))
            mu=qint(2*m-2,q)
            srg(f"symplectic points {q},{m}",qint(2*m,q),q*mu,mu-2,mu)
            for space,v,s in [("AG",n,q),("PG",qint(m+1,q),q+1)]:
                rho=(v-1)//(s-1)
                N=v*rho//s
                K=s*(rho-1)
                if N>K+1:
                    srg(f"{space} lines {q},{m}",N,K,rho-2+(s-1)**2,s*s)
    types=[(2,q,q),(2,q,q*q),(2,q*q,q**3),(3,q,q),(3,q,q**3)]
    if q in (2,8,32,128):
        types.append((4,q,q*q))
    for h,s,t in types:
        for a,b in sorted({(s,t),(t,s)}):
            add(f"polygon points h={h},{a},{b}",[a*(b+1)]+[a*b]*(h-1),
                [1]*(h-1)+[b+1])
    for g in (3,4,6):
        add(f"polygon flags {g},{q}",[2*q]+[q]*(g-1),[1]*(g-1)+[2])

for name,v,k,l,m in [
    ("Petersen",10,3,0,1),("Clebsch",16,5,0,2),("Gewirtz",56,10,0,2),
    ("Hoffman-Singleton",50,7,0,1),("Higman-Sims",100,22,0,6),("M22",77,16,0,4),
    ("Cameron",231,30,9,3),("McLaughlin",275,112,30,56),("Brouwer-Haemers",81,20,1,6),
    ("Schlaefli",27,16,10,8),("Suzuki",1782,416,100,96),("Hall-Janko",100,36,14,12),
    ("Co2",2300,891,378,324),("Fi22",3510,693,180,126),("Fi23",31671,3510,693,351),
    ("G2(4)",416,100,36,20)]:
    srg(name,v,k,l,m)

for name,B,C in [
    ("Sylvester",[5,4,2],[1,1,4]),("Perkel",[6,5,2],[1,1,3]),
    ("Wells",[5,4,1,1],[1,1,4,5]),("Klein",[7,4,1],[1,2,7]),
    ("Conway-Smith",[10,6,4,1],[1,2,6,10]),("Hall-Janko near octagon",[10,8,8,2],[1,1,4,5]),
    ("Gosset",[27,10,1],[1,10,27]),("icosahedron",[5,2,1],[1,2,5]),
    ("dodecahedron",[3,2,1,1,1],[1,1,1,2,3]),("Coxeter",[3,2,2,1],[1,1,1,2]),
    ("Pappus",[3,2,2,1],[1,1,2,3]),("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3]),
    ("Foster",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3]),
    ("IIF",[7,6,4,4,4,1,1,1],[1,1,1,2,4,4,6,7]),
    ("Golay perfect cosets",[23,22,21],[1,2,3]),
    ("Golay extended cosets",[24,23,22,21],[1,2,3,24]),
    ("Golay parity double",[23,22,21,20,3,2,1],[1,2,3,20,21,22,23])]:
    add(name,B,C)
    if all(b+c==B[0] for b,c in zip(B[1:]+[0],C)):
        half("half of "+name,B,C)

# Extract some additional realized halves directly from translation graphs.
def cayley_array(steps):
    steps=sorted(set(steps)-{0})
    dist={0:0}
    queue=deque([0])
    while queue:
        v=queue.popleft()
        for s in steps:
            w=v^s
            if w not in dist:
                dist[w]=dist[v]+1
                queue.append(w)
    layers={}
    for v,i in dist.items():
        inward=sum(dist[v^s]==i-1 for s in steps)
        outward=sum(dist[v^s]==i+1 for s in steps)
        if layers.setdefault(i,(inward,outward))!=(inward,outward):
            return
    d=max(layers)
    return [layers[i][1] for i in range(d)],[layers[i][0] for i in range(1,d+1)]

cols=[1]
for _ in range(22):
    x=cols[-1]<<1
    cols.append(x^0xae3 if x&2048 else x)
for removed in [(),(0,),(0,1),(0,1,2),(0,1,3),(0,1,2,3)]:
    S=[v for j,v in enumerate(cols) if j not in removed]
    for puncture in (False,True):
        T=S[:]
        if puncture:
            for j in removed:
                u=cols[j]
                T=[min(x,x^u) for x in T] if len(removed)==1 else T
            if len(removed)>1:
                space={0}
                for j in removed:
                    space|={x^cols[j] for x in space}
                T=[min(x^y for y in space) for x in S]
        for parity in (0,2048):
            arr=cayley_array([x^parity for x in T])
            if arr:
                B,C=arr
                name=f"Golay derived {removed},puncture={puncture},parity={bool(parity)}"
                add(name,B,C)
                if all(b+c==B[0] for b,c in zip(B[1:]+[0],C)):
                    half("half of "+name,B,C)

@lru_cache(None)
def residues(K):
    xs,M=[0],1
    for p,e in sp.factorint(K).items():
        P=int(p**e)
        inv=pow(M,-1,P)
        xs=[x+M*(((v-x)*inv)%P) for x in xs for v in (0,1)]
        M*=P
    return tuple(sorted(x or K for x in xs))

def valencies(K,bound):
    tmax=bound*(bound-1)//K
    if tmax<=3000:
        for t in range(1,tmax+1):
            z=4*K*t+1
            r=isqrt(z)
            if r*r==z:
                yield (1+r)//2,t
    else:
        for k in residues(K):
            if k>bound:
                break
            if k>=2:
                yield k,k*(k-1)//K

def parents(B,C):
    K=B[0]
    for k,t in valencies(K,K-B[1]+1):
        assert 1<=t<=k and k*(k-1)==K*t
        c=[0,1]
        for j,Cj in enumerate(C,1):
            a,r=divmod(t*Cj,c[-1])
            if r or not 1<=a<=k:
                break
            c.append(a)
            if j==len(C):
                if a<k:
                    c.append(k)
                b=tuple(k-z for z in c[:-1])
                assert all(t*B[l]==b[2*l]*b[2*l+1] for l in range(len(B)))
                yield b,tuple(c[1:])
                break
            if a==k:
                break
            v,r=divmod(t*B[j],k-a)
            if r or not 1<=v<k:
                break
            c.append(k-v)

# Leading principal minors form a Sturm chain for the symmetrizable
# layer matrix. Variations at x/Q count eigenvalues strictly above x/Q.
def screen(B,C):
    k,d=B[0],len(B)
    bc=[b*c for b,c in zip(B,C)]
    def sturm(x,Q):
        p,v=1,x
        changes,last=0,1
        for j in range(d+1):
            if v:
                s=1 if v>0 else -1
                changes+=s!=last
                last=s
            if j<d:
                p,v=v,x*v-Q*Q*bc[j]*p
        return changes,v==0
    lo,hi,Q=0,k,1
    while hi-lo>1:
        x=(lo+hi)//2
        n,z=sturm(x,1)
        if z and n==1:
            lo=hi=x
            break
        if n>=2: lo=x
        else: hi=x
    def refine():
        nonlocal lo,hi,Q
        x=lo+hi
        lo,hi,Q=2*lo,2*hi,2*Q
        n,z=sturm(x,Q)
        if z and n==1: lo=hi=x
        elif n>=2: lo=x
        else: hi=x
    pairs=[(i,j) for i in range(d//2+1,d-1) for j in (d-1,d)]+[(d-1,d)]
    ties=set()
    for bits in (32,72,160,320,640,1280,2560):
        while lo!=hi and Q.bit_length()<=bits: refine()
        A=[(1,1,1)]
        for j in range(d):
            L,U,T=A[-1]
            P,V,_=A[-2] if j else (0,0,1)
            f=bc[j-1]*Q*Q if j else 0
            prods=(lo*L,hi*L,lo*U,hi*U)
            A.append((min(prods)-f*V,max(prods)-f*P,T*Q*B[j]))
        if any(U>=T for L,U,T in A[1:]):
            continue
        signs={}
        for i,j in pairs:
            l,u,s=A[i]; L,U,t=A[j]
            lower=i*i*s*(t-U)-j*j*t*(s-l)
            upper=i*i*s*(t-L)-j*j*t*(s-u)
            if upper<0: signs[i,j]=-1
            elif lower>0: signs[i,j]=1
            elif lower==upper==0 or (i,j) in ties: signs[i,j]=0
        if len(signs)==len(pairs):
            W=[(F(i*i*T,T-L),F(i*i*T,T-U)) if i else (0,0)
               for i,(L,U,T) in enumerate(A)]
            return signs,W,(lo,hi,Q)
        if bits>=160 and sturm(lo,Q)[0]==2 and sturm(hi,Q)[0]==1:
            x=sp.symbols('x')
            X=sp.Poly(x,x)
            p=[sp.Poly(1,x),X]; t=[1]
            for j in range(d):
                p.append(p[-1]*X-bc[j]*p[-2])
                t.append(t[-1]*B[j])
            for i,j in set(pairs)-signs.keys():
                H=i*i*t[i]*(t[j]-p[j])-j*j*t[j]*(t[i]-p[i])
                G=sp.gcd(p[-1],H)
                if G.degree()>0 and G.count_roots(sp.Rational(lo,Q),sp.Rational(hi,Q)):
                    ties.add((i,j))
    raise ArithmeticError(("uncertified",B,C))

print("distinct realized half arrays catalogued:",len(cat),flush=True)
lifts={}
active=0
for (B,C),name in cat.items():
    found=False
    for b,c in parents(B,C):
        if len(b)>=5:
            lifts[b,c]=(name,B,C)
            found=True
    active+=found
print("halves producing d>=5:",active,"distinct reconstructed arrays:",len(lifts),flush=True)
counts=Counter()
near=[]
hits=[]
for (b,c),(name,B,C) in lifts.items():
    d=len(b)
    sg,W,root=screen(b,c)
    win=d-1 if sg[d-1,d]>0 else d
    counts["endpoint",sg[d-1,d]]+=1
    for i in range(d//2+1,d-1):
        s,t=sg[i,d-1],sg[i,d]
        counts["interior",i%2,s,t]+=1
        if s==t==1:
            hits.append((name,B,C,b,c,i,root))
        if i%2:
            L=W[i][0]/W[win][1]
            U=W[i][1]/W[win][0]
            near.append((L,U,name,b[0],d,i,win,root,b,c))
print("counts (interior: parity, sign vs d-1, sign vs d):",sorted(counts.items()))
print("strict winning index count:",len(hits))
for hit in hits[:20]:
    print("FORMAL HIT (half, B,C,b,c,i,root bracket)",hit)
seen=set()
for L,U,name,k,d,i,j,root,b,c in sorted(near,reverse=True):
    family=name.split()[0:2] if name.startswith(("half of","polygon ","dual polar","halved ","folded ","complement ")) else name.split()[0:1]
    family=tuple(family)
    if family in seen: continue
    seen.add(family)
    print("odd comparison:",name,"(k,d,i,endpoint)",(k,d,i,j),
          "ratio*10^6 bounds",(L*10**6//1,-(-U*10**6//1)),
          "exact="+str(L) if L==U and L.denominator.bit_length()<48 else "")
    if len(seen)==20: break
```
