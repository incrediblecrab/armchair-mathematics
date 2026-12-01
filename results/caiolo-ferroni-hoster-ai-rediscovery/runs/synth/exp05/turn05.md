```python
from itertools import product
from math import comb, factorial
from time import monotonic
import sympy as sp

start = monotonic()
E = 65535
cols = []
for p in range(16):
    a,b,c,d = [(p >> i) & 1 for i in range(4)]
    cols.append(sum(v << i for i,v in enumerate((1,a,b,c,d,a*b,a*c,a*d,b*c))))
seed = [0]*65536
def visit(i,m,piv):
    if i == 16:
        seed[m] = len(piv)
        return
    visit(i+1,m,piv)
    v = cols[i]
    while v and v.bit_length() in piv:
        v ^= piv[v.bit_length()]
    visit(i+1,m|(1<<i),piv|{v.bit_length():v} if v else piv)
visit(0,0,{})
rank = [m.bit_count()+seed[E^m]-seed[E] for m in range(65536)]
F = sorted((m for m in range(65536) if all(rank[m|1<<j]>rank[m]
           for j in range(16) if not m>>j&1)),key=lambda m:(rank[m],m))
r = [rank[m] for m in F]
idx = {m:i for i,m in enumerate(F)}
below = [[j for j in range(i) if F[j]&m==F[j]] for i,m in enumerate(F)]
top = len(F)-1
print("Evaluation dual: flat counts by rank",[r.count(i) for i in range(8)],flush=True)

# Seed symmetry: affine changes fixing the y1 direction and the
# span of y1,y2,y3 preserve the quadratic evaluation row space.
perms = []
for b,c,d in product(range(2,8),range(2,8),range(8,16)):
    if b//2==c//2: continue
    L = [sum(((p&v).bit_count()%2)<<j for j,v in enumerate((1,b,c,d))) for p in range(16)]
    perms.extend(tuple(p^h for p in L) for h in range(16))
def geometry(face):
    GP = [p for p in perms if p[face[-1]]==face[-1] and {p[i] for i in face}==set(face)]
    tables = [[[sum(1<<p[4*j+i] for i in range(4) if (s>>i)&1)
                for s in range(16)] for j in range(4)] for p in GP]
    orbit = [-1]*len(F)
    reps = []
    for i,m in enumerate(F):
        if orbit[i]>=0: continue
        chunks = [m>>(4*j)&15 for j in range(4)]
        reps.append(i)
        for t in tables:
            n = t[0][chunks[0]]|t[1][chunks[1]]|t[2][chunks[2]]|t[3][chunks[3]]
            j = idx[n]
            assert r[i]==r[j] and orbit[j] in (-1,i)
            orbit[j]=i
    faceset = sum(1<<p for p in face)
    n3 = [(m&(faceset^(1<<face[-1]))).bit_count() for m in F]
    n1 = [m>>face[-1]&1 for m in F]
    print("face",face,"seed rank",seed[faceset],"stabilizer",len(GP),
          "flat orbits",len(reps),flush=True)
    return reps,orbit,n3,n1

A = geometry((0,4,8,12))
B = geometry((0,4,2,6))  # y2 <-> y4 takes seed 34 to seed 23

def compute(G,a,b):
    reps,orbit,n3,n1=G
    sz=[m.bit_count()+(a-1)*j+(b-1)*k for m,j,k in zip(F,n3,n1)]
    N=sz[-1]
    nb=(factorial(N).bit_length()+N+8)//8+1
    bits=8*nb
    V=1<<bits
    kb=(2*N+9)//8
    K=1<<(8*kb)
    pw=[(K+1)**i for i in range(N+1)]
    def pack(c):
        return int.from_bytes(b''.join(v.to_bytes(nb,'little') for v in c),'little')
    H={top:[1]}
    c=[1]
    for j in range(1,N+1):
        c=[(i+1)*(c[i] if i<len(c) else 0)+(j-i)*(c[i-1] if i else 0)
           for i in range(j)]
        H[top].append(pack(c))
    for X in reversed(reps[:-1]):
        base={}
        raw={}
        kernels={}
        for Y in range(X,top+1):
            if F[Y]&F[X]!=F[X]: continue
            q=r[Y]-r[X]
            v=sz[Y]-sz[X]
            lo=[Z for Z in below[Y] if Z in base]
            if q:
                bv=sum(base[Z]*(sz[Y]-sz[Z]) for Z in lo if r[Z]+1==r[Y])
                assert bv%q==0
                base[Y]=bv//q
            else:
                base[Y]=1
            ind=[0]*(q+1)
            ind[q]=base[Y]
            for Z in lo: ind[r[Z]-r[X]]+=base[Z]
            # Coefficient t: signed independent-set sum over t-element
            # complements U spanning Y/X. Noncyclic U contribute zero.
            raw[Y]=sum((-1)**i*v0*(pw[v-i]<<(8*kb*i)) for i,v0 in enumerate(ind))
            raw[Y]-=sum(raw[Z] for Z in lo)
            R=orbit[Y]
            kernels[R]=kernels.get(R,0)+(-1)**q*raw[Y]
            if Y==top: mu=sum((-1)**(q-i)*v0 for i,v0 in enumerate(ind))
        vals=[]
        H[X]=vals
        for ell in range(sz[X]+1):
            num=0
            for Y,encoded in kernels.items():
                q=r[Y]-r[X]
                total=ell+sz[Y]-sz[X]
                bb=(encoded*pw[ell]).to_bytes((total+1)*kb,'little')
                tail=H[Y]
                for t in range(q+2,total+1):
                    z=int.from_bytes(bb[t*kb:(t+1)*kb],'little')
                    if z:
                        z*=tail[total-t]
                        num+=(z<<(bits*(t-q)))-(z<<bits)
            v,rem=divmod(num,V-1)
            assert rem==0
            vals.append(mu+v)
    degree=N-r[-1]-1
    bs=H[0][0].to_bytes((degree+1)*nb,'little')
    c=[int.from_bytes(bs[i:i+nb],'little') for i in range(0,len(bs),nb)]
    assert c==c[::-1] and min(c)>0
    return c

def gamma(c):
    d=len(c)-1
    g=[]
    for i in range(d//2+1):
        g.append(c[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def joint(gs,d):
    k=len(gs[0])-1
    vals={}
    def signs(j):
        if j not in vals:
            e,f=divmod(j,64)
            a=round(2**(f/64)*65536)
            b=16-e
            if b<0: a,b=a<<-b,0
            twos=min((a&-a).bit_length()-1,b)
            a,b=a>>twos,b-twos
            sig=[]
            for g in gs:
                v=g[-1]
                for i,t in enumerate(reversed(g[:-1]),1):
                    v=(t<<(b*i))-a*v
                sig.append((v>0)-(v<0))
            vals[j]=sig
        return vals[j]
    for step in (64,32,16,8,4,2,1):
        last=1
        nc=0
        for j in range(-64*(d+8),64*(12+2*d.bit_length())+1,step):
            v,w=signs(j)
            if v==w and v and v!=last:
                last=v
                nc+=1
        nc+=last!=(-1)**k
        if nc==k: return 64//step
    return 0

def sturm(c):
    x=sp.Symbol("x")
    a=sp.Poly.from_list(c[::-1],x,domain=sp.ZZ).sqf_part()
    d=a.degree()
    seq=[a]
    b=a.diff()
    while b:
        seq.append(b)
        rem=a.prem(b if b.LC()>0 else -b)
        a,b=b,-rem.primitive()[1]
    def var(v):
        s=[x>0 for x in v if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (d,var([(-1)**p.degree()*p.LC() for p in seq]),var([p.TC() for p in seq]),
            var([p.LC() for p in seq]))

P=[(1,1),(2,1),(2,2),(2,4),(3,1),(3,3),(3,9),(4,1),(4,4),(4,12),
   (6,1),(6,6),(6,12),(8,1),(8,8),(12,1),(12,12),(16,1),(16,16),(24,1),(24,24)]
for a,b in P:
    tic=monotonic()
    c0,c1=(compute(G,a,b) for G in (A,B))
    g0,g1=gamma(c0),gamma(c1)
    if (a,b)==(2,1):
        assert g0==[2772,4944453,342204286,3895571461,9485249776,3875636387]
        assert g1==[2916,5174801,356955166,4058622189,9877732909,4035240910]
    d=len(c0)-1
    assert min(g0+g1)>0 and d==3*a+b+4
    grid=joint((g0,g1),d)
    if not grid:
        for i,c in enumerate((c0,c1)):
            cert=sturm(c)
            print("individual Sturm",a,b,i,cert,flush=True)
            if cert!=(d,d,0,0):
                print("CHECK",a,b,i,"H* ascending",c,flush=True)
    print("face capacities (a,a,a,b)",(a,b),"degree",d,"constants",(c0[0],c1[0]),
          "joint negative brackets/octave",grid,
          "all gamma larger for 34",all(u<v for u,v in zip(g0,g1)),
          "seconds",round(monotonic()-tic,2),flush=True)
    if (a,b)==(2,2):
        print("all four doubled: gamma vectors",g0,g1,flush=True)
    if monotonic()-start+max(8,3*(monotonic()-tic))>235: break
```
