```python
# A double owner is a point at the intersection of two disjoint finite
# monochrome secants. If there are f finite secants and t opposite points,
# the double owners must save exactly f-t owners relative to one per secant.
# Test this simultaneously for every parameter of a one-parameter skeleton.
# If the generic double-owner packing is impossible, the residual parameters
# form a finite list; test full completions there over exact number fields.
import base64,zlib,hashlib
from itertools import accumulate,combinations
from functools import lru_cache,reduce
from collections import Counter
from math import gcd,lcm
from fractions import Fraction
from time import monotonic
import sympy as sp

pack=r"""c-ozmZERCz6vz2LPw&ff@7mhZt!d|I)^&B`C1axyHrJ8Wy<%Y$h9EM>kYKVv1_lKbViW~mh*MMsg9V}l`2YfoMiD|n3@!v>bP_ZKAs~Uc1Qd+O2R?Y7d)sa#8iTh<&+q@7bDp<*&Yh%d-lkNrCOBTxyiYEu2^NrjAJM7)B7z;rn;(vATDYVmSYzmEyIj>eE89gs9NM373e_|`gYc<Z+LonZa&6i(#kSKE4rw{Lll2ub8J|oAt6n0Tn%$}%ghFr>Ux32fsummtIo<;Wx-&47pa;=ev?bH%L$E4bqGzByJ+z>Z(tn|CxNVzj>(au6V%cKa#4X&0=@j{aV9W?TTN2YHS9a9AV8Q&*$FPTbQ4^Y{x)kpoY)6IeGL3N8(@z9+mw(LUz#6&$=Kht7(LyMpcxP*!q{6zT713&Cv^P?Jg^656MB|;YF%6nU8*vpxIXu{WmDzAAGt`SWv4j%b1@Yw%=Y?44d+wNY1OY{9JPeQUvU@O>2+iv;wqYY$cB58`Uc7^rZg@_^R(&Wxj#<k{JRaSLZY(N0MxG)gx9J3`K4TqOKFbOX;)1DPqu~$|eO6RjT_Q2g{{vpf3jf06FzBs$KS(e7Dg?>BQmrnn&9dd8cj4KO7w7gsh&1j-;~Q4SQLL;whNgF6)dEjf3(r&w&r}QdO|b`>X+nEsdV(hKN4r_^PPF&P*^<S35&Z_nC1#2J2wp(RVMgmGPof_&wM*92Z5C6z<)-E}bhAZ;=VU##Rei|nx3DxV`b)a0qPlSc;j_@P;*R9QR3@!?yO?TY=PtS2Y0M6Og)l8A>xq{Z3)9Tc-^z-Pp?!^R2FKSAvdHtV(8N(+M?Y<$OVVX~Tf(W1-h;O=V-o@`s#Bde#42_`a|-9DSo<wDb3u3lOB*+VE|>TdX5mL5;S0>1v+5KsGvRcWmQ!#34$oe0I*WbzrP=_J?H=E-Sm8Sl;Zmklw@sUL0Y5R*rTHo+uAH0P3}2mH$roAIb&4?qp2RcDzQaX|@jLxZ&!t*dj7``zewT@UE?oXdRVto3ggeZzi+zaAZdhkp<^J+@R75K`z!+B5k|Xiga19mVI-PnUz7;n~d33ukBEF!osl;gC06BURR}gV66&dser)7pqjK!)%_6L50ZZ*;nt3D^&MwIU1+p%7^TIm4aLRXt@rmGGM2l$+3YO9<_!_Dy{>?WgFcknT~_pw<Tg57sFSVibGOvwvF2l4PWM4I$mS2SMHi!H2=Su9T#4jQ?>f;!n?iMEOBL`HN|>**QMgJjmR3o<G<(6D|8VfQ$~Q2Y#97EibUk;ik!G+v|qd=4Ye7f8%0e`+5hgG^+_oh%=~tt_7b#RQCSE%m~eFm5oNL~4+QS8sp_cno)901d0okKi3lFA9j{+I!$Xa#5^=M9h2}*YUIb(s1ib!|6+-46v0c;Z<$36YMVcmyJ?6<YNGwDFh4-FwQNK591)=U<`_bK**mW$`n=<%j7c1OwKs_k9-<of(PszIB8X;Gli=;8W^L=9CF?X545ERi?$Z9{)C`4ixpPL?86M}S)&};T>EikfUyyl*)byn?T53B!}ck1>KR^@lTpbVP?)JRn9ROR2*)VFD>K5S@`r|loObfRPGLJV!RgHIn)_A84j*mgp=G3FDxG}f3L^%_{nN|k_g$?4jV@KqoX|@CAFq(Bj}-n5HLY7;"""
raw=zlib.decompress(base64.b85decode(pack))
assert hashlib.sha256(raw).hexdigest()=="93940aa29bbbe13d44398aa290246baa62561e58741a2319cf9bf41812b65836"
it=iter(raw)
def get():
    x=k=0
    while True:
        t=next(it);x|=(t&127)<<k
        if t<128:return x
        k+=7
def seq():return tuple(accumulate(get() for _ in range(get())))
rd,bd=([seq() for _ in range(get())] for _ in range(2))
jobs=[(i,j) for i in range(len(rd)) for j in seq()]
assert len(jobs)==597 and not list(it)
dr={5,16,23,31,35,36,38,39,45}
db={0,1,3,4,6,7,8,9,10,11,12,13,21,22,23,26,33,35,43,44,45,47,48,49,51,52,54,55,57,61,71,76,78,82,83,84,85,86,87,88,89,92}
sector=set(map(int,"7 11 18 19 24 27 30 36 37 39 44 51 53 110 128 135 137 145 149 156 157 162 164 165 168 174 175 177 182 190 194 201 202 207 210 213 219 220 222 227 229 231 233 235 240 242 246 248 254 256 351 353 355 356 378 380 382 383 451 453 470 472 484 486 541 543 546 548 556 560 567 568 573 576 579 585 586 588 593".split()))
live={k for k,(i,j) in enumerate(jobs) if i not in dr and j not in db and k not in sector}
assert len(live)==137
def bits(x):
    while x:
        h=x&-x;yield h.bit_length()-1;x^=h

x=sp.symbols('x')
from sympy.polys.rings import ring
R,T=ring('x',sp.ZZ)
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def norm(v):
    g=reduce(lambda a,b:a.gcd(b),v)
    if not g:return v
    w=tuple(q.exquo(g) for q in v)
    return w if next(q for q in w if q).LC>0 else tuple(-q for q in w)
def plan(n,e):
    N=n+1;full=(1<<N)-1;dp={}
    for fr in combinations(range(N),4):
        S=sum(1<<i for i in fr)
        if all((m&S).bit_count()<=2 for m in e):dp[S]=(0,fr,())
    for S in range(full):
        if S not in dp:continue
        d,fr,order=dp[S]
        for i in bits(full^S):
            ls=[tuple(bits(m&S))[:2] for m in e if m>>i&1 and (m&S).bit_count()>=2][:2]
            U=S|(1<<i);v=d+2-len(ls)
            if v<=1 and (U not in dp or dp[U][0]>v):dp[U]=(v,fr,order+((i,ls),))
    return dp.get(full)
def coords(n,fr,order):
    z,o=R.zero,R.one;ps=[None]*(n+1)
    for i,p in zip(fr,[(o,z,z),(z,o,z),(z,z,o),(o,o,o)]):ps[i]=p
    for i,ls in order:
        if len(ls)==1:
            a,b=ls[0];ps[i]=tuple(u+T*v for u,v in zip(ps[a],ps[b]))
        else:
            h,k=(cross(ps[a],ps[b]) for a,b in ls)
            ps[i]=norm(cross(h,k))
    return ps
@lru_cache(None)
def factors(co):
    if len(co)<=1:return ()
    if len(co)==2:return (co,)
    f=sp.Poly.from_list(list(reversed(co)),gens=x,domain=sp.ZZ)
    return tuple(tuple(int(q) for q in reversed(g.all_coeffs())) for g,m in f.factor_list()[1])
def coef(p):
    if not p:return ()
    g=p.content()*(1 if p.LC>0 else -1)
    return tuple(int(p.get((i,),0))//int(g) for i in range(p.degree()+1))
def masks(n,e):
    return list(e)+[(1<<i)|(1<<j) for i,j in combinations(range(n+1),2)
                    if not any((m>>i&1) and (m>>j&1) for m in e)]
def local_data(n,e,ps):
    F=[];P=[]
    for m in masks(n,e):
        i,j,*_=bits(m);h=norm(cross(ps[i],ps[j]))
        (P if m>>n else F).append((m,h))
    return F,P

# Exact fiber solver, using homogeneous integer coefficient vectors.
# Reducing a coordinate modulo a nonmonic polynomial requires the SAME
# clearing denominator for all three coordinates.
def finish(n,ps,F,P,mod):
    deg=len(mod)-1
    def trim(v):
        while v and not v[-1]:v.pop()
        return tuple(v)
    def mul(a,b):
        if not a or not b:return ()
        z=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):z[i+j]+=u*v
        return z
    def sub(a,b):
        return trim([(a[k] if k<len(a) else 0)-(b[k] if k<len(b) else 0) for k in range(max(len(a),len(b)))])
    def red(v):
        q=list(v)
        while len(q)>deg:
            g=Fraction(q.pop(),mod[-1]);s=len(q)-deg
            if g:
                for k in range(deg):q[s+k]-=g*mod[k]
        return trim(q)
    def normk(v):
        u=[red(q) for q in v]
        den=lcm(*(c.denominator for q in u for c in q))
        w=tuple(tuple(int(c*den) for c in q) for q in u)
        # Normalize by a field scalar to deduplicate projective points.
        if not any(w):return None
        return w
    def cr(a,b):
        return normk([sub(mul(a[(i+1)%3],b[(i+2)%3]),mul(a[(i+2)%3],b[(i+1)%3])) for i in range(3)])
    def on(v,h):
        q=[0]*(2*deg)
        for a,b in zip(v,h):
            for k,c in enumerate(mul(a,b)):q[k]+=c
        return not red(q)
    def cv(a):return normk([tuple(int(v.get((k,),0)) for k in range(v.degree()+1)) if v else () for v in a])
    ps=list(map(cv,ps));F=[cv(h) for m,h in F];P=[cv(h) for m,h in P]
    t=17-n;full=(1<<len(F))-1
    for a,b in combinations(F,2):
        root=cr(a,b)
        if not root or any(on(root,h) for h in P):continue
        vs=[root]
        for h in F:
            if on(root,h):continue
            for v in ps:
                g=cr(root,v)
                if not g:continue
                q=cr(g,h)
                if q and not any(on(q,l) for l in P) and not any(cr(q,v) is None for v in vs):vs.append(q)
        own=[sum(1<<i for i,h in enumerate(F) if on(q,h)) for q in vs]
        nei=[0]*len(vs);wits={}
        for i,j in combinations(range(len(vs)),2):
            if own[i]&own[j]:continue
            h=cr(vs[i],vs[j])
            if not h:continue
            w=sum(1<<k for k,v in enumerate(ps) if on(v,h))
            if w.bit_count()==1:nei[i]|=1<<j;nei[j]|=1<<i;wits[i,j]=w
        by=[sum(1<<i for i,m in enumerate(own) if m>>k&1) for k in range(len(F))]
        def dfs(ch,can,rem,hit):
            left=t-len(ch)
            if not left:return ch if not rem and (hit&((1<<n)-1))==(1<<n)-1 else None
            if can.bit_count()<left or rem.bit_count()<left:return
            for i in bits(min((can&by[k] for k in bits(rem)),key=int.bit_count)):
                w=hit
                for j in ch:w|=wits[min(i,j),max(i,j)]
                v=dfs(ch+[i],can&nei[i],rem^own[i],w)
                if v:return v
        ans=dfs([0],nei[0],full^own[0],0)
        if ans:return ps,[vs[i] for i in ans]

def run(n,e,recipe):
    _,fr,order=recipe;ps=coords(n,fr,order)
    F,P=local_data(n,e,ps);extra=len(F)-(17-n)
    if not extra:return "no forced double",None
    # Bit 0 denotes the generic fiber. For a nonzero polynomial each
    # irreducible rational factor gets its own bit; include complex roots.
    ix={}
    def zz(p):
        c=coef(p)
        if not c:return -1
        z=0
        for f in factors(c):
            if f not in ix:ix[f]=1<<(len(ix)+1)
            z|=ix[f]
        return z
    valid=-1
    for i,j,k in combinations(range(n+1),3):
        q=(1<<i)|(1<<j)|(1<<k)
        h=zz(dot(cross(ps[i],ps[j]),ps[k]))
        valid&=h if any((m&q)==q for m in e) else ~h
    if not valid:return "excluded",("intrinsic",0,0)
    anchors=[]
    for (m,h),(k,l) in combinations(F,2):
        if m&k:continue
        a=norm(cross(h,l))
        usable=valid
        for _,line in P:usable&=~zz(dot(a,line))
        if usable:anchors.append((a,usable,[zz(dot(a,line)) for _,line in F],m|k))
    edge={}
    for i,j in combinations(range(len(anchors)),2):
        a,u,_,_=anchors[i];b,v,_,_=anchors[j]
        if not u&v:continue
        h=cross(a,b)
        one=two=0
        for q in ps:
            z=zz(dot(h,q));two|=one&z;one|=z
        edge[i,j]=one&~two
    def pack(bit):
        ow=[];avail=0
        for i,(_,u,v,_) in enumerate(anchors):
            z=sum(1<<j for j,s in enumerate(v) if s&bit)
            ow.append(z)
            if u&bit:avail|=1<<i
        nei=[0]*len(ow)
        for (i,j),w in edge.items():
            if w&bit and not ow[i]&ow[j]:nei[i]|=1<<j;nei[j]|=1<<i
        def dfs(can,left):
            if not left:return True
            if can.bit_count()<1:return False
            while can:
                b=can&-can;i=b.bit_length()-1;can^=b
                s=ow[i].bit_count()-1
                if s<=left and dfs(can&nei[i],left-s):return True
            return False
        return dfs(avail,extra)
    if valid&1 and pack(1):
        return "generic packing", (len(anchors),len(ix))
    finite=[f for f,b in ix.items() if valid&b and pack(b)]
    for f in finite:
        ans=finish(n,ps,F,P,f)
        if ans:return "algebraic survivor",(f,ans)
    return "excluded",(len(anchors),len(ix),len(finite))

start=monotonic();items=[]
for n,cat in [(8,rd),(9,bd)]:
    counts=Counter(jobs[k][n-8] for k in live)
    for i,c in counts.items():
        rec=plan(n,cat[i])
        if rec:items.append((-c,n,i,rec))
print("one-parameter skeletons to test",[(n,i,-c) for c,n,i,_ in sorted(items)],flush=True)
dead=[];stat=Counter()
for c,n,i,rec in sorted(items):
    if monotonic()-start>240:break
    st,info=run(n,(rd if n==8 else bd)[i],rec);stat[st]+=1
    if st=="excluded":dead.append((n,i))
    print("base",n,i,st,info,flush=True)
ex=[k for k in sorted(live) if any((n,jobs[k][n-8]) in dead for n in (8,9))]
print("statuses",dict(stat),"excluded base dictionary indices",dead)
print("new exclusions among 137 before intersecting turn 14:",len(ex),ex)
```
