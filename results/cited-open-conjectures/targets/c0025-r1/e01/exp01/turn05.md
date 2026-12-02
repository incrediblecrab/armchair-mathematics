```python
from collections import Counter, deque
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from time import monotonic
import random
import numpy as np

start = monotonic()
V = np.arange(4096, dtype=np.int32)
def sc(a, x):
    if a == 0: return x*0
    if a == 1: return x
    y = ((x >> 1) & 0x55555555) ^ (((x ^ (x >> 1)) & 0x55555555) << 1)
    return y if a == 2 else x ^ y
def wt(x): return ((x | (x >> 1)) & 0x555).bit_count()
def norm(x): return min(x, sc(2,x), sc(3,x))
lines = sorted({norm(x) for x in range(1,4096) if wt(x)%2 == 0})
idx = {x:i for i,x in enumerate(lines)}
li = np.zeros(4096, np.int16)-1
for i,x in enumerate(lines):
    for a in (1,2,3): li[sc(a,x)] = i
L = np.array(lines)
def lp(M): return li[M[L]]
def tr(x):
    dot = V*0
    for i in range(6):
        a = (x>>(2*i)) & 3
        dot ^= sc((0,1,3,2)[a], (V>>(2*i)) & 3)
    y = V.copy()
    for i in range(6): y ^= sc((x>>(2*i)) & 3,dot) << (2*i)
    return y
def diag(ds):
    y = V*0
    for i,a in enumerate(ds): y |= sc(a,(V>>(2*i)) & 3) << (2*i)
    return y
def coord(p):
    y = V*0
    for i,j in enumerate(p): y |= ((V>>(2*i))&3) << (2*j)
    return y
oldgen = [coord([1,0,2,3,4,5]), coord([1,2,3,4,5,0]),
          diag([2,3,1,1,1,1]), tr(sum(4**i for i in range(4)))]
outer = diag([2,1,1,1,1,1])
outerinv = outer[outer]
B = frozenset(i for i,x in enumerate(lines) if wt(x)==2 or
              (wt(x)==6 and sum(((x>>(2*j))&3)-1 for j in range(6))%3==0))
assert len(B)==126
pg = [lp(M).tolist() for M in oldgen]
blocks = [B]; seenB = {B}
for A in blocks:
    for p in pg:
        A1 = frozenset(p[i] for i in A)
        if A1 not in seenB: seenB.add(A1); blocks.append(A1)
assert len(blocks)==1408
S = np.array([sorted(b) for b in blocks],dtype=np.int16)
bidx = {row.tobytes():i for i,row in enumerate(S)}
def bp(p):
    return np.array([bidx[r.tobytes()] for r in np.sort(p[S],axis=1)],dtype=np.int16)
Ib = np.arange(len(S),dtype=np.int16)
Il = np.arange(len(L),dtype=np.int16)

# Recover the signed action on the 2816 noncommuting neighbors. A
# transvection that stabilizes a pair fixes both points: if it exchanged
# them it would be the third point of their Fischer line, namely z itself.
rng = random.Random(3510)
gl = []; lg = []
def line_bfs():
    seen = {gl[0]}; tree = [(gl[0],-1,-1)]
    for x,_,_ in tree:
        for j,p in enumerate(lg):
            y=int(p[x])
            if y not in seen: seen.add(y); tree.append((y,x,j))
    return tree
while True:
    x=rng.randrange(693)
    if x in gl: continue
    gl.append(x); lg.append(lp(tr(lines[x])))
    ltree=line_bfs()
    if len(ltree)==693: break
assert len(gl)<18
bg = [bp(p) for p in lg]
# Gauge the edge signs to zero on a spanning tree of the block orbit.
btree=[]; used={0}; bfs=[0]; tree_edges=set()
for x in bfs:
    for j,p in enumerate(bg):
        y=int(p[x])
        if y not in used:
            used.add(y); bfs.append(y); btree.append((x,y,j))
            tree_edges.add((j,min(x,y)))
assert len(bfs)==1408
E=[]; nv=0
for j,p in enumerate(bg):
    e=[0]*1408
    for x in range(1408):
        y=int(p[x])
        if x<y and (j,x) not in tree_edges:
            e[x]=e[y]=1<<nv; nv+=1
    E.append(e)
rows={}
def eq(v):
    while v:
        i=v.bit_length()-1
        if i not in rows: rows[i]=v; return
        v ^= rows[i]
def pairlaw(r,p,e,j):
    q=bg[j]; u=q[p]; d=2 if lg[j][r]==r else 3
    s=[v^E[j][int(x)] for v,x in zip(e,p)]
    if d==2:
        for x,y0 in enumerate(u):
            y=int(y0)
            if x<y: eq(s[x]^s[y])
    else:
        for x,y0 in enumerate(u):
            y=int(y0)
            if x==y: eq(s[x])
            elif x<y and x<int(u[y]): eq(s[x]^s[y]^s[int(u[y])])
def project(v,sol):
    z=0
    while v:
        b=v&-v; v-=b; z^=sol[b.bit_length()-1]
    return z
def compress():
    global nv,E,rows
    sol=[]; free=0
    for i in range(nv):
        if i in rows: sol.append(project(rows[i]^(1<<i),sol))
        else: sol.append(1<<free); free+=1
    E=[[project(v,sol) for v in e] for e in E]
    nv=free; rows={}
for i,r in enumerate(gl):
    for j in range(i): pairlaw(r,bg[i],E[i],j)
compress()
print("Fi22 transvection generators",len(gl),"signed-cover nullity after Coxeter relations",nv,flush=True)
if nv>1:
    reps={gl[0]:(bg[0],E[0])}
    for l,parent,j in ltree[1:]:
        p,e=reps[parent]; a=bg[j]; z=E[j]
        mid=p[a]; p1=a[mid]
        e1=[s^e[int(y)]^z[int(w)] for s,y,w in zip(z,a,mid)]
        reps[l]=(p1,e1)
        if l in gl:
            k=gl.index(l)
            for s,t in zip(e1,E[k]): eq(s^t)
        for k in range(len(gl)): pairlaw(l,p1,e1,k)
        if nv-len(rows)<=1: break
    compress()
print("signed-cover nullity after conjugate-transvection relations",nv,flush=True)

signed = nv==1
if signed:
    se=np.array(E,dtype=np.uint8)
    perms=np.empty((693,1408),dtype=np.int16)
    sg=np.empty((693,1408),dtype=np.uint8)
    perms[gl[0]]=bg[0]; sg[gl[0]]=se[0]
    for l,parent,j in ltree[1:]:
        a=bg[j]; mid=perms[parent,a]
        perms[l]=a[mid]; sg[l]=se[j]^sg[parent,a]^se[j,mid]
    for l in range(693):
        assert not np.any(sg[l,perms[l]==Ib])
        for j,a in enumerate(bg):
            mid=perms[l,a]; k=lg[j][l]
            assert np.array_equal(perms[k],a[mid])
            assert np.array_equal(sg[k],se[j]^sg[l,a]^se[j,mid])
    for j,l in enumerate(gl): assert np.array_equal(se[j],sg[l])
    print("verified signed involutions, fixed blocks and conjugations for all 693 lines",flush=True)

def liftcounts(M):
    p=lp(M); P=bp(p)
    q=int(np.count_nonzero(p==Il)); fixed=P==Ib
    b=int(np.count_nonzero(fixed))
    if not signed: return q,b,None
    k=p[gl]
    diff=se^sg[k[:,None],P[None,:]]
    s=bytearray(1408)
    for x,y,j in btree: s[y]=s[x]^int(diff[j,x])
    s=np.frombuffer(s,dtype=np.uint8)
    for j,a in enumerate(bg): assert np.array_equal(s^s[a],diff[j])
    return q,b,int(s[fixed].sum())

def deg(f): return int(f).bit_length().__sub__(1)//2
def div4(p,f):
    q=0; d=deg(f)
    while p and deg(p)>=d:
        k=2*(deg(p)-d); a=p>>(2*deg(p))
        q^=a<<k; p^=sc(a,f)<<k
    return q,p
irr=[]
for d in range(1,7):
    for f in range(4**d,2*4**d):
        if all(div4(f,g)[1] for g in irr if 2*deg(g)<=d): irr.append(f)
@lru_cache(None)
def fac(p):
    ans=[]
    for f in irr:
        if deg(f)>deg(p): break
        m=0
        while p!=1:
            q,r=div4(p,f)
            if r: break
            p=q; m+=1
        if m: ans.append((f,m))
    assert p==1
    return ans
@lru_cache(None)
def star(f):
    d=deg(f); a=f&3
    return sum(sc(a,(0,1,3,2)[(f>>(2*i))&3])<<(2*(d-i)) for i in range(d+1))
def charpoly(M):
    cols=[int(M[4**i]) for i in range(6)]; vals=[1]+[0]*63
    for mask in range(1,64):
        r=mask.bit_count()-1; bits=mask; v=0
        while bits:
            b=bits&-bits; bits-=b; j=b.bit_length()-1; u=vals[mask^b]
            v^=sc((cols[j]>>(2*r))&3,u)
            if j==r: v^=u<<2
        vals[mask]=v
    return vals[-1]
def typ(M):
    cp=charpoly(M); assert cp&3==1
    out=[]
    for f,m in fac(cp):
        if f>star(f): continue
        if m==1: out.append((f,(1,))); continue
        d=deg(f); T=V
        for i in reversed(range(d)): T=M[T]^sc((f>>(2*i))&3,V)
        U=T; last=0; w=[]
        for _ in range(m):
            ker=int(np.count_nonzero(U==0)); dim=(ker.bit_length()-1)//(2*d)
            assert ker==4**(dim*d)
            w.append(dim-last); last=dim
            if dim==m: break
            U=T[U]
        assert sum(w)==m
        out.append((f,tuple(w)))
    return tuple(out)
def centralizer(t):
    c=Q(1)
    for f,w in t:
        d=deg(f)*(1 if f==star(f) else 2)
        c*=2**(d*sum(i*i for i in w))
        for u,v in zip(w,w[1:]+(0,)):
            for j in range(1,u-v+1): c*=1-Q((-1)**(d*j),2**(d*j))
    assert c.denominator==1
    return int(c)
def scaled(t,a):
    out=[]
    for f,w in t:
        d=deg(f)
        g=sum(sc((1,a,sc(a,a))[(d-i)%3],(f>>(2*i))&3)<<(2*i) for i in range(d+1))
        out.append((min(g,star(g)),w))
    return tuple(sorted(out))
GU=2**15*prod(2**i-(-1)**i for i in range(1,7)); SU=GU//3
assert GU==centralizer(typ(V)) and SU//3==9196830720
seen=set(); mass=0; law=Counter(); Flaw=Counter()
def record(M):
    global mass
    t=typ(M)
    if t in seen: return False
    orbit={scaled(t,a) for a in (1,2,3)}
    assert t in orbit and seen.isdisjoint(orbit)
    c=centralizer(t); assert GU%c==0
    n=(GU//c)*len(orbit)
    seen.update(orbit); mass+=n
    for _ in range(3):
        q,b,j=liftcounts(M)
        law[q,b]+=n
        if signed:
            Flaw[1+q+2*j]+=n; Flaw[1+q+2*(b-j)]+=n
        M=outer[M[outerinv]]
    return True
# Seed all scalar and scalar-transvection classes explicitly. Whenever
# a new class is obtained also try its powers, to find small classes.
record(V); record(tr(lines[0]))
todo=deque(oldgen)
rng=random.Random(222324); M=V
while mass<SU and monotonic()-start<246:
    if todo: A=todo.popleft()
    else:
        for _ in range(rng.randrange(9,24)): M=oldgen[rng.randrange(4)][M]
        A=M
    if record(A):
        P=A
        for j in range(2,34):
            P=A[P]
            if j in (2,3,4,5,6,7,8,9,10,11,12,15,16,21,22,24,30,32,33):
                todo.append(P)
print("GU classes with determinant 1:",len(seen),"accounted SU mass:",mass,"of",SU,flush=True)
assert mass==SU
assert sum(law.values())==3*SU
assert sum(q*n for (q,b),n in law.items())==sum(b*n for (q,b),n in law.items())==3*SU
thr=Q(89,325)
N22=2*(SU//3)*3510
N23=2*N22*31671
N24=N23*306936
def show(name,x,N):
    print(name,x,"difference",x-thr,"325D-89|G| (same bound direction)",N*(325*x-89),flush=True)

if signed:
    den=6*SU
    assert sum(Flaw.values())==den and sum(f*n for f,n in Flaw.items())==3*den
    print("Fi22 stabilizer fixed-point histogram (F, #elements in 2.U6(2)):",
          [(f,Q(n*2*(SU//3),den)) for f,n in sorted(Flaw.items())])
    d22=1-sum(Q(n,den*f) for f,n in Flaw.items())
    print("Fi22 degree",3510,"|G|",N22,"D",N22*d22,flush=True)
    assert (N22*d22).denominator==1
    show("Fi22 exact",d22,N22)
    # P_G(fix=f) = P_H(fix=f)/f for f>0, by transitivity.
    P22={f:Q(n,den*f) for f,n in Flaw.items()}
    P22[0]=d22
    show("Fi23 lower",sum(p*Q(f,1+f) for f,p in P22.items()),N23)

    # In 2.Fi22 acting on 31671 points, F>=1+f and
    # F=1+f mod 2, since the noncommuting neighbors form z-pairs.
    # E F=3 (rank three). If 11 divides the order of the quotient
    # element then F=1: neither U6(2) nor O7(3), the commuting-point
    # and noncommuting-pair stabilizers in Fi22, has order divisible by 11.
    # A Sylow subgroup of order 11 guarantees at least 1/11 such elements:
    # their proportion is (10/11)/|N(P):C(P)|.
    def affine_min(f,lamb):
        a=1+f
        return min(Q(1,1+u)+lamb*u for u in range(a,a+32,2))
    ans=[]
    for j in range(1,12):
        lam=Q(1,(j+1)*(j+3))
        v=sum(p*affine_min(f,lam) for f,p in P22.items())-3*lam
        v+=Q(1,11)*(Q(1,2)+lam-affine_min(0,lam))
        ans.append((v,lam))
    val,lam=max(ans)
    print("Fi24' incidence bound slope:",lam)
    show("Fi24' lower (not an exact count)",val,N24)
else:
    lo22=sum(Q(n,3*SU)*(1-(Q(1,1+q)+Q(1,1+q+2*b))/2)
             for (q,b),n in law.items())
    hi22=sum(Q(n,3*SU)*(1-Q(1,1+q+b)) for (q,b),n in law.items())
    lo23=sum(Q(n,3*SU*(2+q+b)) for (q,b),n in law.items())
    show("Fi22 lower",lo22,N22); show("Fi22 upper",hi22,N22)
    show("Fi23 lower",lo23,N23)
print("elapsed",round(monotonic()-start,1),flush=True)
```
