```python
from pathlib import Path
from collections import Counter, deque
from fractions import Fraction as Q
from math import prod
from functools import lru_cache
import random, shutil, sys, time
import numpy as np

# Look for packaged data even if the GAP executable is not on PATH.
for root in {Path.cwd(), Path(sys.prefix), Path("/usr"), Path("/opt")}:
    for pat in ("share/gap*/pkg/*[Cc][Tt][Bb][Ll]*",
                "lib/python*/site-packages/*/share/gap/pkg/*[Cc][Tt][Bb][Ll]*",
                "share/julia/artifacts/*/share/gap/pkg/*[Cc][Tt][Bb][Ll]*",
                "*/share/gap/pkg/*[Cc][Tt][Bb][Ll]*", "ctbllib*/data/cto*",
                "ctbllib*/tbl/cto*", "gap-character-tables*.deb"):
        for p in root.glob(pat):
            print("CTblLib candidate:", p)

# Independently bound the Fischer actions using the restriction of the
# 3510-point Fi22 action to H=2.U6(2). Its H-subdegrees are 1,693,2816.
# The central involution fixes the 693 singular lines and interchanges
# the members of each of 1408 pairs. On pairs PSU6(2) acts on the
# cosets of U4(3).2 (the projective reduction of reflection group G34).
# Use all three diagonal-outer translates, so the choice of embedding
# among the three conjugate under PGU is immaterial.
V = np.arange(4096, dtype=np.int32)
def sc(a, x):
    if a==0: return x*0
    if a==1: return x
    y=((x>>1)&0x55555555) ^ (((x^(x>>1))&0x55555555)<<1)
    return y if a==2 else y^x
def normline(x):
    return min(x,sc(2,x),sc(3,x))
def wt(x):
    return ((x|(x>>1))&0x555).bit_count()
lines=sorted({normline(x) for x in range(1,4096) if wt(x)%2==0})
assert len(lines)==693
index={x:i for i,x in enumerate(lines)}
def lineperm(M):
    return tuple(index[normline(int(M[x]))] for x in lines)
def coordperm(p):
    M=V*0
    for i,j in enumerate(p): M|=((V>>(2*i))&3)<<(2*j)
    return M
def diagonal(ds):
    M=V*0
    for i,s in enumerate(ds): M|=sc(s,(V>>(2*i))&3)<<(2*i)
    return M
def refl_ones(k):
    z=V*0
    for i in range(k): z^=(V>>(2*i))&3
    return V ^ (z*sum(4**i for i in range(k)))
gen=[coordperm([1,0,2,3,4,5]), coordperm([1,2,3,4,5,0]),
     diagonal([2,3,1,1,1,1]), refl_ones(4)]
pg=[lineperm(s) for s in gen]
outer=lineperm(diagonal([2,1,1,1,1,1]))
def rootline(x):
    if wt(x)==2: return True
    if wt(x)!=6: return False
    return sum(((x>>(2*i))&3)-1 for i in range(6))%3==0
B=frozenset(i for i,x in enumerate(lines) if rootline(x))
assert len(B)==126
queue=deque([B]); blocks={B}
while queue:
    A=queue.popleft()
    for p in pg:
        T=frozenset(p[i] for i in A)
        if T not in blocks:
            blocks.add(T); queue.append(T)
assert len(blocks)==1408, len(blocks)
systems=[]
for _ in range(3):
    systems.append(np.array([sorted(b) for b in blocks],dtype=np.int16))
    blocks={frozenset(outer[i] for i in b) for b in blocks}
print("Fi22 local orbit models:",len(lines),[len(s) for s in systems],flush=True)

# Exact class census for SU6(2) by GU6(2)-classes in it. A random walk
# only discovers representatives; completeness is certified by class mass.
# Polynomials and vectors have two bits per F4 coefficient, w^2=w+1.
def deg(p): return (int(p).bit_length()-1)//2
def divmod4(p,f):
    q=0
    while p and deg(p)>=deg(f):
        k=2*(deg(p)-deg(f)); a=p>>(2*deg(p))
        q^=a<<k; p^=sc(a,f)<<k
    return q,p
irred=[]
for d in range(1,7):
    for f in range(4**d,2*4**d):
        if all(divmod4(f,h)[1] for h in irred if 2*deg(h)<=d):
            irred.append(f)
@lru_cache(None)
def factors(p):
    out=[]
    for f in irred:
        if deg(f)>deg(p): break
        m=0
        while p!=1:
            q,r=divmod4(p,f)
            if r: break
            p=q; m+=1
        if m: out.append((f,m))
    assert p==1
    return out
def star(f):
    d=deg(f); a=f&3
    # Reciprocal followed by Frobenius; inverse of conjugate(a) is a.
    t=0
    for i in range(d+1):
        z=(f>>(2*i))&3
        t|=sc(a,(0,1,3,2)[z])<<(2*(d-i))
    return t
def charpoly(M):
    cols=[int(M[4**i]) for i in range(6)]
    vals=[1]+[0]*63
    for mask in range(1,64):
        r=mask.bit_count()-1; bits=mask; v=0
        while bits:
            b=bits&-bits; bits-=b; j=b.bit_length()-1
            u=vals[mask^b]; v^=sc((cols[j]>>(2*r))&3,u)
            if j==r: v^=u<<2
        vals[mask]=v
    return vals[-1]
def classtype(M):
    cp=charpoly(M); assert cp&3==1
    info=[]
    for f,m in factors(cp):
        if f>star(f): continue
        if m==1: info.append((f,(1,))); continue
        d=deg(f); L=V.copy()
        for i in reversed(range(d)):
            L=M[L]^sc((f>>(2*i))&3,V)
        T=L; widths=[]; last=0
        for k in range(1,m+1):
            ker=int(np.count_nonzero(T==0))
            dim=(ker.bit_length()-1)//(2*d)
            assert ker==4**(dim*d)
            widths.append(dim-last); last=dim
            if dim==m: break
            T=L[T]
        assert sum(widths)==m
        info.append((f,tuple(widths)))
    return tuple(info)
def centralizer(typ):
    c=Q(1)
    for f,widths in typ:
        d=deg(f)*(1 if f==star(f) else 2)
        c*=2**(d*sum(u*u for u in widths))
        for u,v in zip(widths,widths[1:]+(0,)):
            for j in range(1,u-v+1):
                c*=1-Q((-1)**(d*j),2**(d*j))
    assert c.denominator==1
    return int(c)
GU=2**15*prod(2**i-(-1)**i for i in range(1,7))
SU=GU//3
assert SU//3==9196830720
assert centralizer(classtype(V))==GU
rng=random.Random(222324)
seen=set(); mass=0; law=Counter(); M=V.copy()
deadline=time.monotonic()+210
while mass<SU and time.monotonic()<deadline:
    for _ in range(rng.randrange(9,24)): M=gen[rng.randrange(len(gen))][M]
    typ=classtype(M)
    if typ in seen: continue
    seen.add(typ); c=centralizer(typ)
    assert GU%c==0
    n=GU//c
    p=np.array(lineperm(M),dtype=np.int16)
    q=int(np.sum(p==np.arange(693)))
    for S in systems:
        b=int(np.sum(np.all(np.sort(p[S],axis=1)==S,axis=1)))
        law[q,b]+=n
    mass+=n
assert mass==SU,(len(seen),mass,SU)
assert sum(law.values())==3*SU
assert sum(q*n for (q,b),n in law.items())==3*SU
assert sum(b*n for (q,b),n in law.items())==3*SU
print("complete GU classes in SU:",len(seen),"SU mass",mass)
print("(fixed singular lines, fixed pairs, mass in units of 1/(3*SU)):",
      sorted((q,b,n) for (q,b),n in law.items()))

# For the two lifts of each quotient element the numbers of fixed cosets
# are A+2j and A+2(b-j), A=1+q. Convexity yields exact rational bounds
# without choosing a lift or assuming any class fusion from element orders.
# delta(Fi22) = 1-E_H[1/F]. For Fi23 the centralizer of a transposition
# acts on the 3510 commuting neighbors through Fi22. Thus
# delta(Fi23)>=E_Fi22[f/(1+f)]=E_H[1/(1+F)] by incidence counting.
lo22=hi22=lo23=Q(0)
for (q,b),n in law.items():
    p=Q(n,3*SU); A=1+q
    lo22+=p*(1-(Q(1,A)+Q(1,A+2*b))/2)
    hi22+=p*(1-Q(1,A+b))
    lo23+=p*Q(1,1+A+b)
for desc,x in [("Fi22 lower",lo22),("Fi22 upper",hi22),("Fi23 lower",lo23)]:
    print(desc,x,"minus threshold",x-Q(89,325),float(x))
```
