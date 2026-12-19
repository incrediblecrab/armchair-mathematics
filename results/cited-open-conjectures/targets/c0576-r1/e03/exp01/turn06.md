```python
from itertools import combinations as ch, permutations, product
from collections import Counter
from math import comb
from time import monotonic
import ctypes as ct
from ctypes.util import find_library

E=255
pts=[1<<i for i in range(8)]
def sub(s,n): return [sum(t) for t in ch([p for p in pts if p&s],n)]
pairs=[17,34,68,136]; X=85
Q=[p|q for p,q in ch(pairs,2) if p|q!=X]
H=Q+[h for h in sub(E,3) if all(h&k!=h for k in Q)]
L=sub(E,2)
I={l:[h for h in H if h&l==l] for l in L}
J={h:sub(h,2) for h in H}
stars={h:[[p|q for q in sub(h^p,1)] for p in sub(h,1)] for h in H}
match={h:[(i,j) for i,j in ch(J[h],2) if not i&j] for h in H}
gp=[]
for perm in permutations(range(4)):
    if {perm[0],perm[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(perm[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        gp.append({s:sum(im[i] for i in range(8) if s&(1<<i)) for s in L+H})
def canon(S,g):
    v=tuple(sorted(S))
    return not any(tuple(sorted(f[s] for s in S))<v for f in g)
def C(n,k):return comb(n,k) if n>=k else 0
def vp(a,b,c):
    v=a**3-sum(x**3 for x in c.values())
    p=C(a-1,3)-sum(C(x,3) for x in c.values())
    for l,y in b.items():
        d=a+(len(I[l])-1)*y-sum(c[h] for h in I[l])
        v+=(len(I[l])-1)*y**3-3*d*y*y
        p+=(len(I[l])-1)*C(y,3)+(1-d)*C(y,2)
    return v,p

# Charge the entire volume cost of each heavy line upfront. The remaining
# cost at H is c^3 - sum_heavy(3*c*b^2-2*b^3) - (# light lines in H);
# there is also a nonnegative global cost 1+3*delta per light line.
# Exactly enumerate all locally legal plane states through height three.
charges={}
for h in (H[0],next(h for h in H if h.bit_count()==3)):
    for heights in product(range(4),repeat=len(J[h])):
        b=dict(zip(J[h],heights))
        for c in range(max(heights),4):
            if any(sum(b[l] for l in st)>c for st in stars[h]):continue
            if any(b[i]+b[j]>c for i,j in match[h]):continue
            heavy=tuple(sorted(y for y in heights if y>=2))
            u=c**3-sum(3*c*y*y-2*y**3 for y in heavy)-heights.count(1)
            key=heavy,c
            charges[key]=min(u,charges.get(key,u))
print("local minimum volume charges",sorted(charges.items()))
assert all(u>=0 for u in charges.values()) and charges[(),3]==21
for n in (1,2):
    f=11-3*n
    print("a=6, m=2, c<=3, n=",n,"negative P forces free tall >=",f,
          "hence V <=",216-n*(8+3*4*4)-f*charges[(),3])
# n=3 already excluded by 13 exact UNSAT answers last turn.

# If a plane K has height a-1, lines outside K have height <=1.
# For l inside K, write c_H=b_l+e_H at other planes through l;
# [l,E] says sum e_H<=1. All other planes have height <=1.
# The displayed cancellation is per pencil, for all b and all k.
for a in range(3,31):
    for b in range(a):
        for k in {len(j) for j in I.values()}:
            for e in (0,1):
                d=1-e
                assert ((k-1)*C(b,3)+(1-d)*C(b,2)
                        ==(k-1-e)*C(b,3)+e*C(b+1,3))
print("c_K=a-1 cancellation checked a=3..30; identity uses Pascal only")

z=ct.CDLL(find_library("z3")); ptr=ct.c_void_p
def sig(n,r,*args):
    f=getattr(z,n);f.argtypes=list(args);f.restype=r;return f
cfg=sig("Z3_mk_config",ptr);mk=sig("Z3_mk_context",ptr,ptr)
dc=sig("Z3_del_config",None,ptr);dz=sig("Z3_del_context",None,ptr)
ev=sig("Z3_eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)
def topnef(b,c):
    out=["(set-logic QF_LRA)"]
    for u in [0]+pts:
        w={p:f"x{u}_{p}" for p in pts if p!=u}
        def su(s):return "(+ 0 "+" ".join(x for p,x in w.items() if p&s)+")"
        for p,x in w.items():
            out += [f"(declare-const {x} Real)",f"(assert (>= {x} {b[u|p] if u else 0}))"]
        out.append(f"(assert (= {su(E)} 6))")
        for s,v in {**b,**c}.items():
            if v and u&s==u:out.append(f"(assert (>= {su(s)} {v}))")
    out.append("(check-sat)")
    q=cfg();ctx=mk(q);dc(q)
    try:r=ev(ctx,"\n".join(out).encode()).decode().strip()
    finally:dz(ctx)
    assert r in ("sat","unsat"),r
    return r=="sat"

def quick(b,c):
    pos=[(s,y) for dic in (b,c) for s,y in dic.items() if y]
    for u in [0]+pts:
        req=[(s^u,y) for s,y in pos if s&u==u]
        avail=E^u
        while True:
            d={}
            for s,y in req:
                t=s&avail
                if not t:return False
                d[t]=max(d.get(t,0),y)
            new=avail
            for (s,y),(t,z) in ch(d.items(),2):
                if s&t:continue
                if y+z>6:return False
                if y+z==6:new &= s|t
            if new==avail:break
            avail=new
    return True

def close(B,T):
    b={l:B.get(l,0) for l in L}
    c={h:max(3*int(h in T),max(b[l] for l in J[h])) for h in H}
    if not quick(b,c):return
    while True:
        change=False
        for h in H:
            v=max(c[h],max(sum(b[l] for l in st) for st in stars[h]),
                  max((b[i]+b[j] for i,j in match[h]),default=0))
            if v>3:return
            change |= v!=c[h];c[h]=v
        for l in L:
            k=len(I[l]);v=max(b[l],(sum(c[h] for h in I[l])-6+k-2)//(k-1))
            if v>B.get(l,1):return
            change |= v!=b[l];b[l]=v
        if not change:return b,c

# With one height-three line and c<=3, its pencil is fixed. Other
# heavy lines and it are pairwise disjoint with no common plane, so at
# most one height-two line fits. P=3-3*n2-#free_tall. Retain exactly
# 4-3*n2 free tall planes; drop the remainder to obtain an upper bound
# on V using the least closure. If a completion is nef the closure
# is nef: local intervals hold by construction, top intervals get easier.
stats=Counter(); hits=[]; start=monotonic()
for l in L:
    if not canon((l,),gp):continue
    stab=[g for g in gp if g[l]==l]
    for j in [None]+[j for j in L if not j&l and not set(I[l])&set(I[j]) and canon((j,),stab)]:
        B={l:3};grp=stab
        if j is not None:B[j]=2;grp=[g for g in stab if g[j]==j]
        free=[h for h in H if all(h not in I[i] for i in B)]
        n2=int(j is not None)
        for T in ch(free,4-3*n2):
            if not canon(T,grp):continue
            stats[n2,"critical support orbits"]+=1
            r=close(B,T)
            if r is None:continue
            b,c=r;v,p=vp(6,b,c)
            assert p<=-1
            stats[n2,"closed after tight-support filter"]+=1
            if v<=0:continue
            stats[n2,"positive cube"]+=1
            if not quick(b,c) or not topnef(b,c):continue
            stats[n2,"nef positive cube"]+=1
            hits.append((v,p,{s:y for s,y in b.items() if y},{s:y for s,y in c.items() if y}))
    print("anchor",l,"cumulative",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
print("a=6, m=3, c<=3 results:",dict(stats),"hits",hits[:3])
```
