```python
from itertools import product
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
import hashlib, time

I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
    a,b,c,d=H; t=a*d-b*c
    return d*t,-b*t,-c*t,a*t
F=[I]
for H in F:
    for G in (A,B):
        K=mm(H,G)
        if K not in F: F.append(K)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,K)] for K in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; c,d,j=gen[s]; c,d=mv(F[h],(c,d))
    return x+c,y+d,mt[h][j]
ff=[tuple(int(z<0) for z in mv(H,(1,1))) for H in F]
def obj(p,h,a,b):
    return (*mv(F[p],(a,b)),mt[p][h])
R=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def leng(u):
    x,y,j=u; c,d=mv(F[j],(1,1))
    return sum(abs(i*x+k*y+(i*c+k*d)//12) for i,k in R)
def dual(n,H):
    a,b=n; A,B,C,D=H
    return a*A+b*C,a*B+b*D
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
D=[tuple(max(dual(n,H)[i] for H in F) for i in (0,1)) for n in ns]
dirs={}
for H in F:
    for G,v in ((A,(2,-3)),(B,(-1,2))):
        S=fi[mm(mm(H,G),inv(H))]; V=mv(H,v)
        if next(a for a in V if a)<0: V=tuple(-a for a in V)
        dirs[S]=V
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    s=next(s for s in range(3) if leng(step(w,s))<leng(w))
    old=supp(step(w,s)); G=gen[s]; out=[]
    for h in range(12):
        k=mt[h][G[2]]; X,Y=mv(F[k],G[:2]); u,v=old[h],old[k]
        if v is not None: v=tuple(t+i*X+j*Y for (i,j),t in zip(ns,v))
        out.append(v if u is None else u if v is None else tuple(map(max,u,v)))
    return tuple(out)
states=list(product(range(12),repeat=2))
off=[leng(obj(p,h,*ff[h]))-10*ff[h][0]-6*ff[h][1] for p,h in states]
invix=[fi[inv(H)] for H in F]
rep=[mt[p][h] for p,h in states]
pp=[[ns.index(dual(n,inv(H))) for n in ns] for H in F]
# All length-one and length-three upward edges. The parallel normal is
# invariant under the finite reflection; its equality is the complete
# reflection test since the coroot vector is primitive.
rules=[[] for _ in states]
for i,(r,g) in enumerate(states):
    for j,(s,h) in enumerate(states):
        refl=mt[rep[j]][invix[rep[i]]]
        if refl not in dirs: continue
        vx,vy=dirs[refl]
        assert gcd(vx,vy)==1
        n=(vy,-vx)
        u=dual(n,F[r]); v=dual(n,F[s])
        t0,t1=v[0]-u[0],v[1]-u[1]
        assert t0*t1>=0
        for gap in (1,3):
            k=gap-off[j]+off[i]
            if k<0 or k%2: continue
            for m in range(k//2+1):
                n_=k//2-m
                dc,dd=2*m-n_,2*n_-3*m
                assert gap==10*dc+6*dd+off[j]-off[i]
                C=max(ff[g][0],ff[h][0]-dc)
                E=max(ff[g][1],ff[h][1]-dd)
                z=-v[0]*dc-v[1]*dd
                if t0<0 or t1<0: t,T,Z=-t0,-t1,-z
                else: t,T,Z=t0,t1,z
                rem=Z-t*C-T*E
                if rem<0 or (t==T==0 and rem): continue
                if t and T:
                    if not any((rem-t*k)%T==0 for k in range(rem//t+1)): continue
                elif (t or T) and rem%(t or T): continue
                rules[i].append((gap,j,dc,dd,C,E,t,T,Z))
def active(rule,c,d):
    gap,j,dc,dd,C,E,t,T,Z=rule
    return c>=C and d>=E and t*c+T*d==Z
cap=[1,1]
for rows in rules:
    for gap,j,dc,dd,C,E,t,T,Z in rows:
        cap[0]=max(cap[0],C,1+Z//t if t else 0)
        cap[1]=max(cap[1],E,1+Z//T if T else 0)
print("short-edge rule counts, coordinate saturation:",Counter(rule[0] for rows in rules for rule in rows),cap)
for gap in (1,3):
    allshift=set(); sizes=Counter()
    for i,rs in enumerate(rules):
        g=i%12
        for c in range(ff[g][0],cap[0]+1):
            for d in range(ff[g][1],cap[1]+1):
                rr=[r for r in rs if r[0]==gap and active(r,c,d)]
                sizes[len(rr)]+=1
                allshift.update(r[2:4] for r in rr)
    print("gap",gap,"shifts",sorted(allshift),"out-degree histogram",dict(sorted(sizes.items())))
print("rule SHA256:",hashlib.sha256(repr(rules).encode()).hexdigest())

# Join exact cover and short-edge rules BEFORE estimating saturation caps:
# x -> y (cover) -> z (gap 1 or 3). The domain is a rectangle, intersected
# with at most two nonnegative two-variable equalities.
st=time.monotonic()
patterns=Counter(); shifts=Counter(); shby=defaultdict(set)
for i,rs in enumerate(rules):
    for e in rs:
        k,j,dc,dd,C,E,t,T,Z=e
        if k!=1: continue
        for f in rules[j]:
            l,h,ec,ed,U,V,u,v,W=f
            c=max(C,U-dc); d=max(E,V-dd)
            z=Z-t*c-T*d; w=W-u*(c+dc)-v*(d+dd)
            if min(z,w)<0: continue
            bound=min([z//t for _ in [0] if t]+[w//u for _ in [0] if u]+[10000])
            ok=False
            for a in range(bound+1 if (t or u) else 1):
                zz=z-t*a; ww=w-u*a
                if T and zz%T or v and ww%v: continue
                if not T and zz or not v and ww: continue
                if T and v and zz//T!=ww//v: continue
                ok=True; break
            if ok:
                shifts[dc+ec,dd+ed]+=1; shby[i].add((dc+ec,dd+ed))
                patterns[k+l]+=1
print("admissible two-edge templates:",dict(patterns),"distinct net shifts:",sorted(shifts))
print("shift counts per start residue:",dict(Counter(map(len,shby.values()))))

# Canonicalize the entire top polygon table in the bottom chamber's frame.
# At ALL vertices whose dominant coordinates and chamber match, two tops
# with the same canonical table and length offset give identical defects.
# For short neighbors in other chambers we need their relative chamber too.
for a0,b0 in product(range(3),repeat=2):
    tables={}; individual=set(); multiplicities=Counter()
    for z,(p,h) in enumerate(states):
        a,b=a0+ff[h][0],b0+ff[h][1]; S=supp(obj(p,h,a,b))
        loss=tuple(None if t is None else tuple(A*a+B*b-m for (A,B),m in zip(D,t)) for t in S)
        for r in range(12):
            T=tuple(None if loss[mt[r][g]] is None else tuple(loss[mt[r][g]][n] for n in pp[r])
                    for g in range(12))
            key=(off[z],T); tables.setdefault(key,(p,h,r)); multiplicities[key]+=1
            for g in range(12):
                if T[g] is None: continue
                individual.add((off[z],T[g],tuple(T[mt[s][g]] for s in sorted(dirs))))
    print("top cap",(a0,b0),"canonical chamber tables",len(tables),"individual stencils",len(individual),
          "max table multiplicity",max(multiplicities.values()),flush=True)
print("seconds for rule joins and table census:",round(time.monotonic()-st,2))
```
