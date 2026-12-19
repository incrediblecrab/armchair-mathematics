```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from sympy.combinatorics import Permutation, PermutationGroup

# Co1/Co3: the norm-6 lines are exactly the nonsingular vectors of
# Leech/2Leech. Count these in a fixed space by its quadratic Gauss sum.
G, H = 4157776806543360000, 495766656000
assert G//H == 8386560
M24 = PermutationGroup([Permutation(p) for p in (
    list(range(1,23))+[0,23],
    [23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0],
    [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21])])
E=np.eye(24,dtype=np.int64)
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
bs=[(pol<<j)|((pol.bit_count()%2)<<23) for j in range(12)]
code={0}
for w in bs:
    code |= {x^w for x in code}
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
octads=sorted(w for w in code if w.bit_count()==8)
short=[]
for i,j in combinations(range(24),2):
    for s in (-4,4):
        short.append(4*E[i]+s*E[j])
for o in octads:
    ii=list(bits(o))
    for a in range(0,256,2):
        if not a.bit_count()%2:
            w=np.zeros(24,dtype=np.int64)
            w[ii]=[-2 if a>>k&1 else 2 for k in range(8)]
            short.append(w)
for a in code:
    w=np.array([-1 if a>>i&1 else 1 for i in range(24)])
    for k in range(24):
        u=w.copy()
        u[k]*=-3
        if u[0]>0:
            short.append(u)
short=np.array(short,dtype=np.int16)
assert short.shape==(98280,24)
v=np.ones(24,dtype=np.int64)
v[23]=5
W=short[np.abs(short@v)==24].astype(np.int64)
W[W@v==-24]*=-1
lines=np.array(sorted(t for w in W if (t:=tuple(w))<tuple(v-w)))
assert lines.shape==(276,24)
ix={tuple(w):i for i,u in enumerate(lines) for w in (u,v-u)}
U=2*lines-v
gram=U@U.T
assert set(np.unique(abs(gram)))=={16,80}
sign=gram<0
# For fixed a,b, the mask of c with negative triple product is intrinsic.
def mask(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
nb=[mask(s) for s in sign]
full=(1<<276)-1
T=[[nb[i]^nb[j]^(full if sign[i,j] else 0) for j in range(276)] for i in range(276)]

gen=[8*E[0]]+[4*(E[i]-E[0]) for i in range(1,24)]
gen += [np.array([2*((w>>j)&1) for j in range(24)]) for w in bs]
gen += [np.ones(24,dtype=np.int64)-4*E[0]]
Bm=hermite_normal_form(Matrix(np.array(gen).T))
B=np.array(Bm,dtype=np.int64)
Bi=np.array(8*Bm.inv(),dtype=np.int64)
assert abs(Bm.det())==2**36 and np.array_equal(Bi@B,8*E)
bw=2**np.arange(24,dtype=np.int64)
gramB=B.T@B
assert not np.any(gramB%8) and not np.any(gramB.diagonal()%16)
qdiag=int((gramB.diagonal()//16%2)@bw)
pair=[int(k) for k in (gramB//8%2)@bw]
def polar(x,y):
    return sum((pair[i]&y).bit_count() for i in bits(x))%2
def quad(x):
    return ((x&qdiag).bit_count()+sum((pair[i]&x&((1<<i)-1)).bit_count() for i in bits(x)))%2
def fixed_mod(M):
    Z=Bi@M@B
    assert not (Z%64).any()
    col=(((Z//64-E)%2).T@bw).tolist()
    piv={}
    null=[]
    for i,w in enumerate(col):
        a=1<<i
        while w:
            k=w.bit_length()-1
            if k not in piv:
                piv[k]=(w,a)
                break
            b,c=piv[k]
            w^=b
            a^=c
        else:
            null.append(a)
    F=1<<len(null)
    gauss=1
    while null:
        a=null.pop()
        j=next((i for i,b in enumerate(null) if polar(a,b)),None)
        if j is None:
            gauss*=0 if quad(a) else 2
        else:
            b=null.pop(j)
            gauss*=-2 if quad(a) and quad(b) else 2
            null=[w^(b if polar(w,a) else 0)^(a if polar(w,b) else 0) for w in null]
    return F,(F-gauss)//2

def mon(p):
    return E[:,p.array_form].T
# An octad-sextet involution sends v to the vector with -3 at the
# other three tetrad positions and +1 elsewhere. Conjugate their point
# stabilizer back to obtain a second subgroup fixing v.
tet=(1<<23)|7
sxt=[tet]+[o^tet for o in octads if o&tet==tet]
assert len(sxt)==6 and sum(sxt)==2**24-1
A=-2*E
for o in sxt:
    ii=list(bits(o))
    A[np.ix_(ii,ii)]+=1
A[list(bits(tet)),:]*=-1
assert np.array_equal(A@A,4*E)
w=A@v//2
assert list(w[:3])==[-3]*3 and list(w[3:])==[1]*21
P=PermutationGroup([Permutation(275)])
gs=[]
mats=[8*mon(g) for g in M24.stabilizer(23).generators]
mats += [2*A@mon(g)@A for g in M24.pointwise_stabilizer([0,1,2]).generators]
for M in mats:
    assert np.array_equal(M@v,8*v) and not np.any((Bi@M@B)%64)
    Y=lines@M.T
    assert not np.any(Y%8)
    p=Permutation([ix[tuple(y)] for y in Y//8])
    if not P.contains(p):
        gs.append((p,M))
        P=PermutationGroup([g for g,m in gs])
assert P.order()==H and P.is_transitive()
print("Co3 lattice model: order",H,"generators",len(gs),flush=True)

I=np.arange(276,dtype=np.intp)
def mul(g,h):
    z=g[1]@h[1]
    assert not np.any(z%8)
    return g[0][h[0]], z//8
one=(I,8*E)
def pw(g,e):
    y=one
    while e:
        if e%2:
            y=mul(y,g)
        g=mul(g,g)
        e//=2
    return y
def cyc(p):
    seen=bytearray(276)
    out=[]
    for a in range(276):
        if not seen[a]:
            c=[]
            while not seen[a]:
                c.append(a)
                seen[a]=1
                a=int(p[a])
            out.append(c)
    return out
def colors(cs):
    masks=[sum(1<<i for i in c) for c in cs]
    return [(len(c),tuple(sorted((len(d),sum((T[c[0]][b]&w).bit_count() for b in d)//2)
                                for d,w in zip(cs,masks)))) for c in cs]
rng=Random(1703)
pool=[(np.array(g.array_form,dtype=np.intp),m) for g,m in gs]*5
def walk():
    i,j=rng.sample(range(len(pool)),2)
    a,M=pool[i]
    if rng.randrange(2):
        a,M=np.argsort(a),M.T
    pool[j]=mul(pool[j],(a,M))
    return pool[j]
for _ in range(200):
    walk()
candidates=defaultdict(list)
vis=Counter()
for _ in range(5000):
    g=walk()
    cs=cyc(g[0])
    shape=tuple(sorted(map(len,cs)))
    vis[shape]+=1
    if vis[shape]>25:
        continue
    d=lcm(*shape)
    for e in ([1] if vis[shape]>1 else [i for i in range(1,d) if d%i==0]):
        h=g if e==1 else pw(g,e)
        sig=tuple(sorted(colors(cs if e==1 else cyc(h[0]))))
        if len(candidates[sig])<6:
            candidates[sig].append(h)
def chain(cs,cols):
    mult=Counter()
    for c,col in zip(cs,cols):
        mult[col]+=len(c)
    order=sorted(zip(cs,cols),key=lambda a:(mult[a[1]]/min(6,len(a[0])),-len(a[0]),a[0][0]))
    seq=[(u,c[j-1] if j else -1,col) for c,col in order for j,u in enumerate(c)]
    _,sg=P.schreier_sims_incremental(base=[u for u,_,_ in seq[:18]])
    strong=[np.array(g.array_form,dtype=np.intp) for g in sg if not g.is_identity]
    stages=[]
    for u,prev,col in seq:
        if not strong:
            break
        R={u:I}
        q=deque([u])
        while q:
            k=q.popleft()
            for g in strong:
                z=int(g[k])
                if z not in R:
                    R[z]=g[R[k]]
                    q.append(z)
        stages.append((u,prev,col,{z:(h,np.argsort(h)) for z,h in R.items()}))
        strong=[g for g in strong if g[u]==u]
    assert prod(len(R) for u,prev,col,R in stages)==H
    return stages
def solver(x,S,y,allowed):
    def ext(j,t,ti):
        if j==len(S):
            return np.array_equal(t[x],y[t])
        u,prev,col,R=S[j]
        if prev>=0:
            entry=R.get(int(ti[y[t[prev]]]))
            if entry is None:
                return False
            h,hi=entry
            return ext(j+1,t[h],hi[ti])
        for v0 in allowed[col]:
            entry=R.get(int(ti[v0]))
            if entry is not None:
                h,hi=entry
                if ext(j+1,t[h],hi[ti]):
                    return True
        return False
    return ext
def fshort(M):
    ans=0
    for s in (-1,1):
        a=short
        for row in sorted(M-s*8*E,key=np.count_nonzero,reverse=True):
            if np.any(row) and len(a):
                a=a[a@row.astype(np.int16)==0]
        ans+=len(a)
    return ans
rows=[]
known=defaultdict(list)
def add(sig,g):
    p,M=g
    cs=cyc(p)
    d=lcm(*map(len,cs))
    if d==1:
        return
    cols=colors(cs)
    allowed=defaultdict(list)
    for c,k in zip(cs,cols):
        allowed[k].extend(c)
    units=[a for a in range(1,d) if gcd(a,d)==1]
    ys=[pw(g,a)[0] for a in units]
    if any(any(solver(z,S,y,allowed)(0,I,I) for y in ys) for z,S in known[sig]):
        return
    S=chain(cs,cols)
    ext=solver(p,S,p,allowed)
    c=1
    for j,(u,prev,col,R) in enumerate(S):
        if prev<0:
            c*=1+sum(ext(j+1,*R[v0]) for v0 in allowed[col] if v0!=u and v0 in R)
    aut=1+sum(solver(p,S,y,allowed)(0,I,I) for y in ys[1:])
    assert H%(c*aut)==0 and len(units)%aut==0
    F,f6=fixed_mod(M)
    f4=fshort(M)
    ff=F-1-f6-f4
    assert f6>0 and ff>=0 and np.array_equal(pw(g,d)[1],8*E)
    rows.append((d,c,len(units)//aut,f4,f6,ff))
    known[sig].append((p,S))
for sig,vv in candidates.items():
    add(sig,vv[0])
def mass():
    return 1+sum(H//c*s for d,c,s,f4,f6,ff in rows)
if mass()<H:
    for sig,vv in candidates.items():
        for g in vv[1:]:
            add(sig,g)
            if mass()==H:
                break
        if mass()==H:
            break
assert mass()==H,(H-mass(),rows)
rows.append((1,H,1,98280,8386560,8292375))
assert fixed_mod(8*E)==(2**24,8386560)
print("Co3 rational rows: (order,centralizer,ordinary split,f4,f6,frames)")
print(sorted(rows))
covered=sum(Fraction(s,c*f6) for d,c,s,f4,f6,ff in rows)
D=(1-covered)*G
assert D.denominator==1
print("Co1/Co3 exact D",D,"delta",1-covered,"325D-89|G|",325*D-89*G)
byorder={d:Fraction(q) for d,q in {
    1:"1/4157776806543360000",2:"39239/12752938598400",3:"341/176359680",
    4:"1061/11612160",5:"17/180000",6:"59/20736",7:"1/1176",8:"79/23040",
    9:"1/486",10:"1/96",11:"1/66",12:"133/2592",14:"1/56",15:"2/45",
    16:"1/32",18:"1/54",20:"3/40",21:"1/21",22:"1/22",23:"2/23",
    24:"5/72",28:"1/28",30:"1/15"}.items()}
for d,c,s,f4,f6,ff in rows:
    if f4==ff==0:
        byorder[d]=byorder.get(d,Fraction())+Fraction(s,c*f6)
assert all((G*m).denominator==1 for m in byorder.values())
print("Co1 mass with a nonzero mod-2 fixed vector by order:",{d:str(m) for d,m in sorted(byorder.items())})
print("Exact mass with no nonzero mod-2 fixed vector:",1-sum(byorder.values()))
```
