```python
from collections import Counter
from functools import lru_cache
from itertools import product
from fractions import Fraction
import ctypes as C, ctypes.util, hashlib

# Audit a possible gap in the passage from capped queries to unbounded
# ones: a failed parallel-facet guard could remove a WHOLE reflection
# family. If that family's width grows on the ray, dropping it would
# invalidate the claimed cancellation with top length. Test that event
# on the entire source-member domain, without using defect nonnegativity.
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
    a,b,c,d=H; s=a*d-b*c
    return s*d,-s*b,-s*c,s*a
def dual(n,H):
    a,b=n; i,j,k,l=H
    return a*i+b*k,a*j+b*l
F=[I]
for H in F:
    for G in (A,B):
        K=mm(H,G)
        if K not in F: F.append(K)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,K)] for K in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; c,d,j=gen[s]; X,Y=mv(F[h],(c,d))
    return x+X,y+Y,mt[h][j]
ff=[tuple(int(z<0) for z in mv(H,(1,1))) for H in F]
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def length(u):
    x,y,h=u; c,d=mv(F[h],(1,1))
    return sum(abs(i*x+j*y+(i*c+j*d)//12) for i,j in roots)
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
D=[tuple(max(dual(n,H)[i] for H in F) for i in (0,1)) for n in ns]
perm=[[ns.index(dual(n,inv(H))) for n in ns] for H in F]
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    s=next(s for s in range(3) if length(step(w,s))<length(w))
    old=supp(step(w,s)); G=gen[s]; out=[]
    for h in range(12):
        k=mt[h][G[2]]; X,Y=mv(F[k],G[:2]); u,v=old[h],old[k]
        if v is not None: v=tuple(t+i*X+j*Y for (i,j),t in zip(ns,v))
        out.append(v if u is None else u if v is None else tuple(map(max,u,v)))
    return tuple(out)
dirs={}
for H in F:
    for G,v in ((A,(2,-3)),(B,(-1,2))):
        s=fi[mm(mm(H,G),inv(H))]; v=mv(H,v)
        dirs[s]=v if next(i for i in v if i)>0 else tuple(-i for i in v)

lib=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def fn(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=args
    return f
ctx=fn("ctx_alloc",ptr)()
rd=fn("set_read_from_str",ptr,ptr,C.c_char_p)
empty=fn("set_is_empty",C.c_int,ptr); free=fn("set_free",ptr,ptr)
digest=hashlib.sha256()
expr=[f"({a}a+{b}b-{i}c-{j}d)".replace("--","+") for (a,b),(i,j) in zip(D,ns)]
@lru_cache(None)
def impossible(a,b,f,g,T,n,loss):
    cs=[f"a{'>=' if a==3 else '='}{a}",f"b{'>=' if b==3 else '='}{b}",
        f"c>={f}",f"d>={g}"]
    cs.extend(f"{e}>={k}" for e,k in zip(expr,T))
    cs.append(f"{expr[n]}<{loss}")
    q="{ [a,b,c,d] : "+" and ".join(cs)+" }"
    digest.update((q+"\n").encode())
    P=rd(ctx,q.encode()); assert P,q
    ans=empty(P); free(P); assert ans in (0,1)
    if not ans: print("nonempty missing-family query:",q,flush=True)
    return bool(ans)

rays={"U":(1,0,1,0),"V":(0,1,0,1),"X":(0,2,1,0),"Y":(2,0,0,3)}
guards={}
for tag,(a,b,c,d) in rays.items():
    slopes=[u*a+v*b-i*c-j*d for (u,v),(i,j) in zip(D,ns)]
    assert min(slopes)>=0
    checks=[]; growth=0
    for s,(dx,dy) in sorted(dirs.items()):
        coeff=[i*dx+j*dy for i,j in ns]
        e=[min(Fraction(k,sign*t) for k,t in zip(slopes,coeff) if sign*t>0)
           for sign in (-1,1)]
        assert all(z.denominator==1 for z in e)
        growth+=sum(e)
        if sum(e)>0:
            checks.extend((s,n) for n,(k,t) in enumerate(zip(slopes,coeff)) if k==t==0)
    assert growth==10*a+6*b
    guards[tag]=checks
    print(tag,"parallel guards with zero slack slope in growing families:",checks)

counts=Counter()
for a,b in product(range(4),repeat=2):
    applicable=[tag for tag,(da,db,_,_) in rays.items()
                if (not da or a==3) and (not db or b==3)]
    if not applicable: continue
    for p,h in product(range(12),repeat=2):
        if a<ff[h][0] or b<ff[h][1]: continue
        S=supp((*mv(F[p],(a,b)),mt[p][h]))
        assert all(t is not None for t in S)
        for r in range(12):
            T=[tuple(u*a+v*b-S[mt[r][g]][n] for (u,v),n in zip(D,perm[r]))
               for g in range(12)]
            for tag in applicable:
                for s,n in guards[tag]:
                    for g in range(12):
                        target=T[mt[s][g]][n]
                        counts[tag,"potential guard"]+=1
                        if target<=T[g][n]: continue
                        counts[tag,"needs feasibility"]+=1
                        assert impossible(a,b,*ff[g],T[g],n,target),(tag,p,h,r,g)
print("guard audit counts:",dict(sorted(counts.items())))
print("distinct nontrivial feasibility inputs:",impossible.cache_info().currsize,
      "SHA256:",digest.hexdigest())

# The arithmetic used by the bit-packed query engine is bounded even
# though the original theorem is not. Bound the fixed-width intermediates
# on every tested representative, including both neighbor shifts.
max_caps=(20,24,20)
bases=[(i,j,0,0) for i in range(4) for j in range(7 if i==0 else 5)]
bases += [(0,j,0,0) for j in range(7)]
bases += [(i,0,0,r) for r in range(3) for i in range((2*r+2)//3,4)]
# Deliberate overapproximation: allow all maxima in all sectors.
amax=max(v[0] for v in bases)+20+2*20
bmax=max(v[1] for v in bases)+24+2*20
cmax=20+20+6
dmax=2+24+3*20+6
slackmax=max(u*amax+v*bmax+abs(i)*cmax+abs(j)*dmax for (u,v),(i,j) in zip(D,ns))
# A better bound than 12*slackmax is not needed here.
assert 6*(1+2*slackmax)+10*amax+6*bmax+6<32768
print("safe representative bounds (a,b,c,d), absolute slack, int16 arithmetic bound:",
      (amax,bmax,cmax,dmax),slackmax,6*(1+2*slackmax)+10*amax+6*bmax+6)
```
