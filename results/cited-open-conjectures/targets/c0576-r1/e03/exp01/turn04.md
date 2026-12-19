```python
from pathlib import Path
src = r'''
from itertools import combinations as ch, permutations, product
from collections import Counter
from math import comb
import ctypes as ct
from ctypes.util import find_library
E=255
pts=[1<<i for i in range(8)]
def sub(s,n): return [sum(t) for t in ch([p for p in pts if p&s],n)]
pairs=[pts[i]|pts[i+4] for i in range(4)]
X=pairs[0]|pairs[2]
Q=[p|q for p,q in ch(pairs,2) if p|q!=X]
H=Q+[h for h in sub(E,3) if not any(h&k==h for k in Q)]
L=sub(E,2)
I={l:[h for h in H if h&l==l] for l in L}
J={h:sub(h,2) for h in H}
stars={h:[[p|q for q in pts if q&h and q!=p] for p in pts if p&h] for h in H}
match={h:[(i,j) for i,j in ch(J[h],2) if not i&j] for h in H}
gp=[]
for perm in permutations(range(4)):
    if {perm[0],perm[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(perm[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        gp.append({s:sum(im[i] for i in range(8) if s&(1<<i)) for s in L+H})
def canon(S,g=gp):
    v=tuple(sorted(S))
    return not any(tuple(sorted(f[s] for s in S))<v for f in g)
def cliques(pool,T=()):
    yield T
    for i,h in enumerate(pool):
        yield from cliques([j for j in pool[i+1:] if (h&j).bit_count()==2],T+(h,))
def C(n,k):return comb(n,k) if n>=k else 0
def vp(a,b,c):
    v=a**3-sum(x**3 for x in c.values())
    p=C(a-1,3)-sum(C(x,3) for x in c.values())
    for l,y in b.items():
        k=len(I[l]);d=a+(k-1)*y-sum(c[h] for h in I[l])
        v+=(k-1)*y**3-3*d*y*y
        p+=(k-1)*C(y,3)+(1-d)*C(y,2)
    return v,p
def local(h,b):
    return max(max(sum(b[l] for l in st) for st in stars[h]),
               max((b[i]+b[j] for i,j in match[h]),default=0))
def close(a,b,c,bmax,cmax):
    b=b.copy();c=c.copy()
    while True:
        change=False
        for h in H:
            n=max(c[h],local(h,b))
            if n>cmax[h]:return
            change |= c[h]!=n
            c[h]=n
        for l in L:
            k=len(I[l])
            n=max(b[l],(sum(c[h] for h in I[l])-a+k-2)//(k-1))
            if n>bmax[l]:return
            change |= b[l]!=n
            b[l]=n
        if not change:return b,c

z=ct.CDLL(find_library("z3"))
def sig(n,rest,*args):
    f=getattr(z,n);f.argtypes=list(args);f.restype=rest;return f
ptr=ct.c_void_p
mkcfg=sig("Z3_mk_config",ptr)
mkctx=sig("Z3_mk_context",ptr,ptr)
delctx=sig("Z3_del_context",None,ptr)
delcfg=sig("Z3_del_config",None,ptr)
ev=sig("Z3_eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)
def smt(cmd):
    cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg)
    try: return ev(ctx,cmd.encode()).decode().strip()
    finally:delctx(ctx)
def nef(a,b,c):
    heights={0:0,E:a,**dict.fromkeys(pts,0),**b,**c}
    cons=[]
    # Intervals ending at H from empty or a point, and intervals ending
    # at E from empty, a point, or a line. Rank-one gaps have no inequalities.
    for G in H+[E]:
        for U in [0]+pts+(L if G==E else []):
            if U&G!=U:continue
            w={p:f"w_{G}_{U}_{p}" for p in pts if p&G and not p&U}
            cons += [f"(declare-const {x} Real)" for x in w.values()]
            def ws(S):
                return "(+ 0 "+" ".join(x for p,x in w.items() if p&S)+")"
            cons.append(f"(assert (= {ws(G)} {heights[G]-heights[U]}))")
            for S in heights:
                if S!=U and S!=G and S&U==U and S&G==S:
                    cons.append(f"(assert (>= {ws(S)} {heights[S]-heights[U]}))")
    res=smt("(set-logic QF_LRA)\n"+"\n".join(cons)+"\n(check-sat)")
    assert res in ("sat","unsat"),res
    return res=="sat"
'''
Path("vamos_closure.py").write_text(src)
exec(src)
assert smt("(set-logic QF_LRA)(declare-const x Real)(assert (= (* 2 x) 1))(check-sat)")=="sat"

# For fixed heavy lines S and tall planes T the signed Euler table is
# constant. The following iteration gives a coordinatewise least completion.
# For [empty,H] the fractional matching dual on <=4 vertices has extreme
# points that are matchings or half-triangles. The latter are dominated by
# a vertex star. Thus `local` enforces both [empty,H] and all [p,H].
# [l,E] is exactly delta>=0 since its plane differences partition E-l.
# [empty,E] and [p,E] can only get harder when heights increase with a fixed.
# Consequently, if a nef completion exists the closure is nef. Its divisor
# exceeds any completion by an effective class, so its cube bounds V above.
Tc=list(cliques(H))
stats=Counter()
summary={}
hits=[]
for n in (1,2):
    for S in ch(L,n):
        if (n==2 and S[0]&S[1]) or not canon(S):continue
        stab=[g for g in gp if {g[l] for l in S}==set(S)]
        for T in Tc:
            P=4-2*n-len(T)+sum(h in I[l] for h in T for l in S)
            if P>=0 or not canon(T,stab):continue
            stats["negative support orbits"]+=1
            b={l:2*int(l in S) for l in L}
            for h,j in ch(T,2):b[h&j]=max(b[h&j],1)
            c={h:3*int(h in T) for h in H}
            r=close(5,b,c,{l:2 if l in S else 1 for l in L},
                          {h:3 if h in T else 2 for h in H})
            if r is None:continue
            b,c=r
            V,p=vp(5,b,c)
            assert p==P
            stats["closed"]+=1
            # Cheap exact tests before the full rational interval system.
            if any(sum(b[l] for l in L if l&p)>5 for p in pts):continue
            if not nef(5,b,c):continue
            stats["nef closures"]+=1
            key=n,P
            cnt,mx=summary.get(key,(0,-10**9))
            summary[key]=cnt+1,max(mx,V)
            if V>0:
                hits.append((S,T,V,P,{l:y for l,y in b.items() if y},
                             {h:y for h,y in c.items() if y}))
print("a=5, m=2, all c<=3:",stats)
print("(#heavy,P) -> (#nef closure orbits, maximum V):",sorted(summary.items()))
print("positive-volume negative-P closures:",len(hits),hits[:2])
```
