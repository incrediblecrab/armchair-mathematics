```python
from collections import Counter
from fractions import Fraction as F
from math import comb
import sympy as sp

# Keys are realized half candidates, not assertions that a parent exists.
cat = {}
def add(name, B, C):
    B, C = tuple(B), tuple(C)
    if len(B) < 2:
        return
    assert len(B) == len(C) and C[0] == 1 and min(B+C) > 0, (name,B,C)
    n = 1
    for b,c in zip(B,C):
        assert n*b % c == 0, (name,B,C)
        n = n*b//c
    cat.setdefault((B,C), name)

def srg(name,v,k,lam,mu):
    assert k*(k-lam-1) == (v-k-1)*mu, name
    if mu and k-lam-1:
        add(name,[k,k-lam-1],[1,mu])
    kc,lc,mc = v-k-1,v-2-2*k+mu,v-2*k+lam
    if mc and kc-lc-1:
        add("complement "+name,[kc,kc-lc-1],[1,mc])

def half(name,B,C):
    c = (0,)+tuple(C)
    h = len(B)//2
    add(name,[B[2*j]*B[2*j+1]//c[2] for j in range(h)],
             [c[2*j]*c[2*j-1]//c[2] for j in range(1,h+1)])

def qi(i,q):
    return (q**i-1)//(q-1)

for n in range(5,101):
    h = n//2
    add(f"cycle {n}",[2]+[1]*(h-1),[1]*(h-1)+[2 if n%2==0 else 1])
for n in range(4,65):
    h = n//2
    add(f"halved cube {n}",[comb(n-2*i,2) for i in range(h)],
        [comb(2*i,2) for i in range(1,h+1)])
    B,C = list(range(n,n-h,-1)),list(range(1,h+1))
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
            # Polar base Q, parameter e=e2/2. Unitary cases have square base.
            Q = q*q if e2%2 else q
            z = q**e2 if e2%2 else q**(e2//2)
            B=[z*Q**i*qi(r-i,Q) for i in range(r)]
            C=[qi(i,Q) for i in range(1,r+1)]
            add(f"dual polar {Q},{r},2e={e2}",B,C)
            if e2==0:
                half(f"half-spin {q},{r}",B,C)
        for t in range(5):
            n=2*r+t
            add(f"Grassmann {q},{n},{r}",
                [q**(2*i+1)*qi(r-i,q)*qi(n-r-i,q) for i in range(r)],
                [qi(i,q)**2 for i in range(1,r+1)])
            m=r+t
            add(f"bilinear {q},{r},{m}",
                [(q**r-q**i)*(q**m-q**i)//(q-1) for i in range(r)],
                [q**(i-1)*qi(i,q) for i in range(1,r+1)])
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
            mu=qi(2*m-2,q)
            srg(f"symplectic points {q},{m}",qi(2*m,q),q*mu,mu-2,mu)
    for h,s,t in [(2,q,q),(2,q,q*q),(2,q*q,q**3),(3,q,q),(3,q,q**3)]+(
            [(4,q,q*q)] if q in (2,8,32,128) else []):
        for a,b in {(s,t),(t,s)}:
            add(f"polygon points h={h},{a},{b}",[a*(b+1)]+[a*b]*(h-1),[1]*(h-1)+[b+1])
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

# All solutions of K | k(k-1) come from independent residues 0,1
# modulo the full prime powers of K. No scan cutoff on k.
from functools import lru_cache
@lru_cache(None)
def residues(K):
    xs,M=[0],1
    for p,e in sp.factorint(K).items():
        P=int(p**e)
        inv=pow(M,-1,P)
        xs=[x+M*(((v-x)*inv)%P) for x in xs for v in (0,1)]
        M*=P
    return sorted(x if x else K for x in xs)

def parents(B,C):
    K=B[0]
    for k in residues(K):
        if not 2<=k<=K-B[1]+1:
            continue
        t=k*(k-1)//K
        if not 1<=t<=k:
            continue
        c=[0,1]
        for j,Cj in enumerate(C,1):
            a,r=divmod(t*Cj,c[-1])
            if r or not 1<=a<=k:
                break
            c.append(a)
            if j==len(C):
                if a<k:
                    c.append(k)
                yield tuple(k-z for z in c[:-1]),tuple(c[1:])
                break
            if a==k:
                break
            b,r=divmod(t*B[j],k-a)
            if r or not 1<=b<k:
                break
            c.append(k-b)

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
    def intervals():
        # Bounds for prod_{l<i} b_l * Q^i * u_i.
        A=[(1,1,1)]
        L=U=1
        T=1
        for j in range(d):
            products=(lo*L,hi*L,lo*U,hi*U)
            f=bc[j-1]*Q*Q if j else 0
            P,V,_=A[j-1] if j else (0,0,1)
            L,U=min(products)-f*V,max(products)-f*P
            T*=Q*B[j]
            A.append((L,U,T))
        if any(U>=T for L,U,T in A[1:]):
            return
        return [(F(i*i*T,T-L),F(i*i*T,T-U)) if i else (0,0)
                for i,(L,U,T) in enumerate(A)]
    pairs=[(i,j) for i in range(d//2+1,d-1) for j in (d-1,d)]+[(d-1,d)]
    ties=set()
    for bits in (32,72,160,320,640,1280):
        while lo!=hi and Q.bit_length()<=bits: refine()
        W=intervals()
        if W is None: continue
        signs={}
        for i,j in pairs:
            a,b=W[i]; c,e=W[j]
            if b<c: signs[i,j]=-1
            elif a>e: signs[i,j]=1
            elif a==b==c==e or (i,j) in ties: signs[i,j]=0
        if len(signs)==len(pairs):
            return signs,W,(lo,hi,Q)
        if bits>=160 and sturm(lo,Q)[0]==2 and sturm(hi,Q)[0]==1:
            x=sp.symbols('x')
            p=[sp.Poly(1,x),sp.Poly(x,x)]
            t=[1]
            for j in range(d):
                p.append(p[-1]*sp.Poly(x,x)-bc[j]*p[-2])
                t.append(t[-1]*B[j])
            for i,j in set(pairs)-signs.keys():
                H=i*i*t[i]*(t[j]-p[j])-j*j*t[j]*(t[i]-p[i])
                G=sp.gcd(p[-1],H)
                if G.degree()>0 and G.count_roots(sp.Rational(lo,Q),sp.Rational(hi,Q)):
                    ties.add((i,j))
    raise ArithmeticError(("uncertified",B,C,lo,hi,Q))

print("distinct catalog arrays:",len(cat),flush=True)
lifts={}
for (B,C),name in cat.items():
    for b,c in parents(B,C):
        if len(b)>=5:
            lifts[b,c]=(name,B,C)
print("distinct reconstructed arrays d>=5:",len(lifts),flush=True)
counts=Counter()
near=[]
hits=[]
for (b,c),(name,B,C) in lifts.items():
    d=len(b)
    sg,W,root=screen(b,c)
    win=d-1 if sg[d-1,d]>0 else d
    counts["endpoint",sg[d-1,d]]+=1
    ratios=[]
    for i in range(d//2+1,d-1):
        s,t=sg[i,d-1],sg[i,d]
        counts["interior",i%2,s,t]+=1
        if s==t==1:
            hits.append((name,B,C,b,c,i,root))
        if i%2:
            ratios.append((W[i][0]/W[win][1],W[i][1]/W[win][0],i))
    if ratios:
        L,U,i=max(ratios)
        near.append((L,U,name,b[0],d,i,win,root,b,c))
print("counts (interior: parity, sign vs d-1, sign vs d):",sorted(counts.items()))
print("strict winning index count:",len(hits))
for hit in hits[:30]: print("FORMAL HIT",hit)
seen=set()
for L,U,name,k,d,i,j,root,b,c in sorted(near,reverse=True):
    family=name.split()[0:2] if name.startswith(("half of","polygon ","dual polar","halved ","folded ")) else name.split()[0:1]
    family=tuple(family)
    if family in seen: continue
    seen.add(family)
    print("odd near miss",name,"(k,d,i,endpoint)",(k,d,i,j),
          "ratio*10^6 in", (int(L*10**6),-(-U*10**6//1)),
          "exact ratio" if L==U and L.denominator.bit_length()<48 else "",
          L if L==U and L.denominator.bit_length()<48 else "")
    if len(seen)==16: break
`` 
