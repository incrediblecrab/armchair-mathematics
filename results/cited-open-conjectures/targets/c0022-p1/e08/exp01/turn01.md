```python
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from math import comb, isqrt
from sympy import factorint
from pathlib import Path

print("Local catalogue filenames:", sorted({p.name for pat in
      ("*drg*", "*intersection*array*", "*distance*regular*") for p in Path(".").glob(pat)}))

CAP = 10**12  # half-graph valency, not number of vertices
catalog = {}
def add(name, b, c, eigen):
    b, c = tuple(b), tuple(c)
    if b[0] > CAP:
        return
    m, K = len(b), b[0]
    eigen = sorted(set(eigen), reverse=True)
    assert len(c) == m and len(eigen) == m+1 and eigen[0] == K
    assert c[0] == 1 and all(v > 0 for v in b+c)
    assert all(x+y <= K for x,y in zip(b+(0,), (0,)+c))
    key = b,c
    if key in catalog:
        assert catalog[key][1:] == (eigen[1],eigen[-1])
    else:
        catalog[key] = (name,eigen[1],eigen[-1])

def br(i,q):
    return i if q == 1 else (q**i-1)//(q-1)

def classical(name,m,q,alpha,beta):
    if not 0 < br(m,q)*beta <= CAP:
        return
    b = [(br(m,q)-br(j,q))*(beta-alpha*br(j,q)) for j in range(m)]
    c = [br(j,q)*(1+alpha*br(j-1,q)) for j in range(1,m+1)]
    e = [br(m-j,q)*(beta-alpha*br(j,q))-br(j,q) for j in range(m+1)]
    assert all(int(x)==x for x in b+c+e)
    add(name,list(map(int,b)),list(map(int,c)),list(map(int,e)))

def half(name,b,c,e):
    # Input is a realized bipartite parent; output H is a catalogue input.
    d,k,t = len(b),b[0],c[1]
    bp,cp = list(b)+[0,0],[0]+list(c)
    nums = [bp[2*j]*bp[2*j+1] for j in range(d//2)]
    dens = [cp[2*j-1]*cp[2*j] for j in range(1,d//2+1)]
    es = [v*v-k for v in e]
    assert all(z%t==0 for z in nums+dens+es)
    add("half:"+name,[z//t for z in nums],[z//t for z in dens],[z//t for z in es])

qs=(2,3,4,5,7,8,9,11,13,16,19,23,25,27,32)
for m in range(2,33):
    for q in range(2,41):
        classical(f"Hamming({m},{q})",m,1,0,q-1)
    for n in range(2*m,2*m+41):
        classical(f"Johnson({n},{m})",m,1,1,n-m)
    for n in (2*m,2*m+1):
        half(f"cube({n})",list(range(n,0,-1)),list(range(1,n+1)),range(n,-n-1,-2))
    n=2*m+1
    # Folded odd cube: quotient identifies complementary binary words.
    add(f"folded cube({n})",[n-j for j in range(m)],range(1,m+1),
        [n-4*j for j in range(m+1)])
    n=2*m
    add(f"folded cube({n})",[n-j for j in range(m)],list(range(1,m))+[n],
        [n-4*j for j in range(m+1)])
    if m>=4:
        half(f"folded cube({n})",[n-j for j in range(m)],list(range(1,m))+[n],
             [n-4*j for j in range(m+1)])
    # Fold J(2s,s) by complementation: at an even midpoint both
    # directions go back; at an odd midpoint only the forward steps merge.
    for s in (2*m,2*m+1):
        add(f"folded Johnson({2*s},{s})",[(s-i)**2 for i in range(m)],
            [i*i*(2 if s==2*i else 1) for i in range(1,m+1)],
            [(s-i)**2-i for i in range(0,s+1,2)])
    add(f"Odd({m+1})",[m+1-(i+1)//2 for i in range(m)],
        [(i+1)//2 for i in range(1,m+1)], [(-1)**i*(m+1-i) for i in range(m+1)])
    for q in qs:
        for delta in range(9):
            classical(f"Grassmann({2*m+delta},{m},{q})",m,q,q,q*br(m+delta,q))
            classical(f"bilinear({m},{m+delta},{q})",m,q,q-1,q**(m+delta)-1)
        betas={1,q,q*q}
        if isqrt(q)**2==q:
            betas.update((isqrt(q),q*isqrt(q)))
        for beta in sorted(betas):
            classical(f"dual polar({m},{q},beta={beta})",m,q,0,beta)
        classical(f"Hermitian({m},{q})",m,-q,-q-1,-(-q)**m-1)
        for n in (2*m,2*m+1):
            classical(f"alternating({n},{q})",m,q*q,q*q-1,q**(n if n%2 else n-1)-1)
            if br(n,q)*(br(n,q)-1)//(q+1) <= CAP:
                half(f"D({n},{q})",[br(n,q)-br(i,q) for i in range(n)],
                     [br(i,q) for i in range(1,n+1)],
                     [br(n-i,q)-br(i,q) for i in range(n+1)])
for q in qs:
    classical(f"E7,7({q})",3,q**4,br(5,q)-1,br(10,q)-1)
    classical(f"affine E6({q})",3,q**4,q**4-1,q**9-1)
    classical(f"triality({q})",3,-q,F(q,1-q),q*q+q)
classical("Witt M24",3,-2,-4,10)
classical("Witt M23",3,-2,-2,5)
classical("extended ternary Golay",3,-2,-3,8)
classical("Gosset",3,1,4,9)

# Graphs in the supplied text, both as H and, when bipartite, via their halves.
# Construct spectra from the actual tridiagonal recurrence rather than assuming them.
from sympy import Poly, symbols, expand
x=symbols('x')
def named(name,b,c,bip=False):
    K=b[0]
    p0,p1=Poly(1,x),Poly(x,x)
    for j in range(1,len(b)+1):
        a=K-(b+[0])[j]-c[j-1]
        p0,p1=p1,Poly(x-a,x)*p1-c[j-1]*b[j-1]*p0
    roots=p1.ground_roots()
    if len(roots)==len(b)+1:
        e=list(map(int,roots))
        add(name,b,c,e)
        if bip and len(b)>=4: half(name,b,c,e)
    else:
        print("Deferred nonintegral spectrum:",name,str(p1.factor_list()))
named("Golay double",[23,22,21,20,3,2,1],[1,2,3,20,21,22,23],True)
named("truncated Golay double",[22,21,20,16,6,2,1],[1,2,6,16,20,21,22],True)
named("shortened Golay",[22,21,20,3,2,1],[1,2,3,20,21,22])
named("Higman-Sims double",[22,21,16,6,1],[1,6,16,21,22],True)
named("Sylvester",[5,4,2],[1,1,4])

@lru_cache(None)
def residues(K):
    # k(k-1)=0 mod K: choose 0 or 1 independently at each prime power.
    rs=[0]
    for p,a in factorint(K).items():
        h=int(p**a)
        v=(K//h)*pow(K//h,-1,h)
        rs += [(r+v)%K for r in rs]
    return sorted(K if r==0 else r for r in rs)

def reconstruct(b,c,k,t):
    C=[0,1]
    def push(num,den,forward):
        v,r=divmod(num,den)
        h=k-v if forward else v
        if r or not C[-1]<=h<=k:
            return False
        C.append(h)
        return True
    for j in range(1,len(b)+1):
        if not push(t*c[j-1],C[-1],False):
            return
        if C[-1]==k:
            return C if j==len(b) else None
        if not push(t*(b+(0,))[j],k-C[-1],True):
            return
        if C[-1]==k:
            return C if j==len(b) else None

def sign(z):
    return (z>0)-(z<0)
def radical(a,b,L):
    # Sign of a*sqrt(L)+b, with rational a,b.
    if not a: return sign(b)
    if not b or sign(a)==sign(b): return sign(a)
    return sign(a)*sign(L*a*a-b*b)

stats=Counter()
diam=Counter()
winners=Counter()
examples=[]
hits=[]
deferred=[]
for (b,c),(name,r,s) in catalog.items():
    K=b[0]
    top=1+K//(-s)  # exactly equivalent to PSD, since c2=k(k-1)/K
    ks=(range(2,top+1) if top<=500 else residues(K))
    for k in ks:
        if not 2<=k<=top or k*(k-1)%K: continue
        stats["integral and PSD"]+=1
        t=k*(k-1)//K
        C=reconstruct(b,c,k,t)
        if C is None: continue
        d=len(C)-1
        assert d in (2*len(b),2*len(b)+1) and C[2]==t and C[-1]==k
        stats["reconstructed"]+=1
        diam[d]+=1
        L=k+t*r
        assert 0<L<k*k
        U=[F(1),F(r,K)]
        for j in range(1,len(b)):
            U.append(((r-K+b[j]+c[j-1])*U[-1]-c[j-1]*U[-2])/b[j])
        assert (r-K+c[-1])*U[-1]==c[-1]*U[-2]
        # D_i=1-u_i=A_i+B_i/sqrt(L). Odd distances include the final
        # odd layer, where b_d=0, not an extrapolation from even scores.
        D=[]
        for i in range(d+1):
            j=i//2
            if i%2:
                z=C[i]*U[j]
                if C[i]<k: z+=(k-C[i])*U[j+1]
                D.append((F(1),-z))
            else:
                D.append((1-U[j],F(0)))
        assert D[1]==(1,-F(L,k))
        assert all(radical(*D[i],L)>0 for i in range(1,d+1))
        def cmp(i,e):
            return radical(i*i*D[e][0]-e*e*D[i][0],i*i*D[e][1]-e*e*D[i][1],L)
        ep=d if cmp(d,d-1)>=0 else d-1
        winners["tie" if cmp(d,d-1)==0 else "d" if ep==d else "d-1"]+=1
        for i in range(d//2+1,d-1):
            p,q=cmp(i,d-1),cmp(i,d)
            stats["eligible interior distances"]+=1
            stats[f"signs {p},{q}"]+=1
            if min(p,q)>0:
                hits.append((name,b,c,k,C,L,i))
        if (d>=5 and ep==d-1 and len(examples)<15) or name=="half:Golay double":
            h=isqrt(L)
            scores=([str(i*i*(D[1][0]+D[1][1]/h)/(D[i][0]+D[i][1]/h))
                     for i in range(d//2+1,d+1)] if h*h==L else f"theta=sqrt({L})")
            examples.append((name,k,d,ep,scores))
print("Distinct realized half inputs:",len(catalog))
print("Counters:",dict(stats))
print("Reconstruction diameters:",sorted(diam.items()))
print("Endpoint comparisons:",dict(winners))
print("Controls:",examples)
print("Strict reversals:",len(hits),hits[:30])
```
