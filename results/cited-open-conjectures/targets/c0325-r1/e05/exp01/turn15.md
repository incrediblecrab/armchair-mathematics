```python
# Close the "anchor not forced" gap for rigid red skeletons. If nine
# finite red secants have nine blue owners, every secant has exactly one.
# Put the first owner at a variable point on its secant. Each remaining
# owner is its projection from one of the eight reds or p. All ensuing
# incidence tests are polynomials of degree at most two in one parameter.
import base64, zlib, hashlib
from itertools import accumulate, combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt

s=r"""c-ozmZERCz6vz2LPw&ff@7mhZt!d|I)^&B`C1axyHrJ8Wy<%Y$h9EM>kYKVv1_lKbViW~mh*MMsg9V}l`2YfoMiD|n3@!v>bP_ZKAs~Uc1Qd+O2R?Y7d)sa#8iTh<&+q@7bDp<*&Yh%d-lkNrCOBTxyiYEu2^NrjAJM7)B7z;rn;(vATDYVmSYzmEyIj>eE89gs9NM373e_|`gYc<Z+LonZa&6i(#kSKE4rw{Lll2ub8J|oAt6n0Tn%$}%ghFr>Ux32fsummtIo<;Wx-&47pa;=ev?bH%L$E4bqGzByJ+z>Z(tn|CxNVzj>(au6V%cKa#4X&0=@j{aV9W?TTN2YHS9a9AV8Q&*$FPTbQ4^Y{x)kpoY)6IeGL3N8(@z9+mw(LUz#6&$=Kht7(LyMpcxP*!q{6zT713&Cv^P?Jg^656MB|;YF%6nU8*vpxIXu{WmDzAAGt`SWv4j%b1@Yw%=Y?44d+wNY1OY{9JPeQUvU@O>2+iv;wqYY$cB58`Uc7^rZg@_^R(&Wxj#<k{JRaSLZY(N0MxG)gx9J3`K4TqOKFbOX;)1DPqu~$|eO6RjT_Q2g{{vpf3jf06FzBs$KS(e7Dg?>BQmrnn&9dd8cj4KO7w7gsh&1j-;~Q4SQLL;whNgF6)dEjf3(r&w&r}QdO|b`>X+nEsdV(hKN4r_^PPF&P*^<S35&Z_nC1#2J2wp(RVMgmGPof_&wM*92Z5C6z<)-E}bhAZ;=VU##Rei|nx3DxV`b)a0qPlSc;j_@P;*R9QR3@!?yO?TY=PtS2Y0M6Og)l8A>xq{Z3)9Tc-^z-Pp?!^R2FKSAvdHtV(8N(+M?Y<$OVVX~Tf(W1-h;O=V-o@`s#Bde#42_`a|-9DSo<wDb3u3lOB*+VE|>TdX5mL5;S0>1v+5KsGvRcWmQ!#34$oe0I*WbzrP=_J?H=E-Sm8Sl;Zmklw@sUL0Y5R*rTHo+uAH0P3}2mH$roAIb&4?qp2RcDzQaX|@jLxZ&!t*dj7``zewT@UE?oXdRVto3ggeZzi+zaAZdhkp<^J+@R75K`z!+B5k|Xiga19mVI-PnUz7;n~d33ukBEF!osl;gC06BURR}gV66&dser)7pqjK!)%_6L50ZZ*;nt3D^&MwIU1+p%7^TIm4aLRXt@rmGGM2l$+3YO9<_!_Dy{>?WgFcknT~_pw<Tg57sFSVibGOvwvF2l4PWM4I$mS2SMHi!H2=Su9T#4jQ?>f;!n?iMEOBL`HN|>**QMgJjmR3o<G<(6D|8VfQ$~Q2Y#97EibUk;ik!G+v|qd=4Ye7f8%0e`+5hgG^+_oh%=~tt_7b#RQCSE%m~eFm5oNL~4+QS8sp_cno)901d0okKi3lFA9j{+I!$Xa#5^=M9h2}*YUIb(s1ib!|6+-46v0c;Z<$36YMVcmyJ?6<YNGwDFh4-FwQNK591)=U<`_bK**mW$`n=<%j7c1OwKs_k9-<of(PszIB8X;Gli=;8W^L=9CF?X545ERi?$Z9{)C`4ixpPL?86M}S)&};T>EikfUyyl*)byn?T53B!}ck1>KR^@lTpbVP?)JRn9ROR2*)VFD>K5S@`r|loObfRPGLJV!RgHIn)_A84j*mgp=G3FDxG}f3L^%_{nN|k_g$?4jV@KqoX|@CAFq(Bj}-n5HLY7;"""
raw=zlib.decompress(base64.b85decode(s))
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

def bits(s):
    while s:
        b=s&-s;yield b.bit_length()-1;s^=b
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def prim(q):
    g=gcd(*q)
    if not g:return tuple(q)
    if next(x for x in q if x)<0:g=-g
    return tuple(x//g for x in q)
def rigid(n,e):
    N=n+1
    for fr in combinations(range(N),4):
        S=sum(1<<i for i in fr)
        if any((m&S).bit_count()>2 for m in e):continue
        vs=dict(zip(fr,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]))
        while True:
            for i in range(N):
                if i in vs:continue
                ls=[list(bits(m&S))[:2] for m in e if m>>i&1 and (m&S).bit_count()>=2]
                if len(ls)>=2:break
            else:break
            l,h=(cross(vs[a],vs[b]) for a,b in ls[:2])
            vs[i]=prim(cross(l,h));S|=1<<i
        if len(vs)!=N:continue
        vs=tuple(vs[i] for i in range(N))
        if (0,0,0) in vs or len(set(vs))!=N:return ()
        for a,b,c in combinations(range(N),3):
            u=(1<<a)|(1<<b)|(1<<c)
            if (not dot(cross(vs[a],vs[b]),vs[c]))!=any((m&u)==u for m in e):return ()
        return vs
    return None

def lines(n,ps):
    fl={prim(cross(a,b)) for a,b in combinations(ps,2)}
    return tuple(sorted(l for l in fl if dot(l,ps[n]))),tuple(sorted(l for l in fl if not dot(l,ps[n])))

# A root cell is either the complement of all exceptional parameters,
# or the real root(s) of one irreducible primitive rational polynomial.
# Conjugate real roots give identical zero tests.
@lru_cache(None)
def rootinfo(q):
    a,b,c=q
    if not c:
        if not b:return None if not a else ()
        return (prim((a,b)),)
    d=b*b-4*a*c
    if d<0:return ()
    h=isqrt(d)
    if h*h!=d:return (prim(q),)
    return tuple(set([prim((b+h,2*c)),prim((b-h,2*c))]))

def single_owner(n,ps,fin,ban):
    # Choose the secant with fewest projection choices first.
    centers=lambda l,h:[v for v in ps if dot(v,l) and dot(v,h)]
    L=min(fin,key=lambda l:sum(len(centers(l,h)) for h in fin if h!=l))
    u,v=[a for a in ps if not dot(a,L)][:2]
    # The omitted point t=infinity is v, already a red and thus forbidden.
    forms=[(u,v)]
    cols=[[0]];ls=[L]+[h for h in fin if h!=L]
    for h in ls[1:]:
        c=[]
        for a in centers(L,h):
            c.append(len(forms))
            forms.append(tuple(cross(h,cross(a,x)) for x in (u,v)))
        cols.append(c)
    polys=set()
    def register(q):
        q=tuple(q)+(0,)*(3-len(q));polys.add(q);return q
    excludes=[]
    for h,ids in zip(ls,cols):
        for i in ids:
            assert len(excludes)==i
            excludes.append([register((dot(k,forms[i][0]),dot(k,forms[i][1])))
                             for k in (*fin,*ban) if h!=k])
    eq={}
    for c,d in combinations(cols,2):
        for i in c:
            for j in d:
                a,b=forms[i];x,y=forms[j]
                q=cross(a,x);e=cross(a,y);f=cross(b,x);h=cross(b,y)
                eq[i,j]=[register((dot(q,k),dot(e,k)+dot(f,k),dot(h,k))) for k in ps]
    cells=sorted({h for q in polys for h in (rootinfo(q) or ())})
    ix={h:1<<(j+1) for j,h in enumerate(cells)}
    allc=(1<<(len(cells)+1))-1
    zz={q:allc if rootinfo(q) is None else sum(ix[h] for h in rootinfo(q)) for q in polys}
    allow=[]
    for ex in excludes:
        mask=allc
        for q in ex:mask&=~zz[q]
        allow.append(mask)
    edges={}
    for (i,j),ws in eq.items():
        one=two=0
        for q in ws:
            two|=one&zz[q];one|=zz[q]
        edges[i,j]=edges[j,i]=one&~two
    stats=[0,0]
    def search(ch,rem,valid):
        stats[0]+=1
        if not rem:
            stats[1]+=1
            for k in range(n):
                witnessed=0
                for a,b in combinations(sorted(ch),2):witnessed|=zz[eq[a,b][k]]
                valid&=witnessed
            if valid:
                j=(valid&-valid).bit_length()-1
                return ("generic" if not j else cells[j-1],tuple(forms[i] for i in ch))
            return
        opts=[]
        for h in rem:
            z=[]
            for j in cols[h]:
                w=valid&allow[j]
                for i in ch:w&=edges[i,j]
                if w:z.append((j,w))
            if not z:return
            opts.append((len(z),h,z))
        _,h,z=min(opts);left=rem-{h}
        for j,w in z:
            r=search(ch+[j],left,w)
            if r:return r
    ans=search([0],set(range(1,len(ls))),allow[0])
    return len(cells),stats,ans

def double_owner(n,ps,fin,ban):
    t=17-n
    @lru_cache(None)
    def allowed(v):return any(v) and all(dot(v,h) for h in ban)
    anchors={a for h,k in combinations(fin,2) if allowed(a:=prim(cross(h,k)))}
    total=0
    for root in sorted(anchors):
        vs=[root]+sorted({v for h in fin if dot(root,h) for p in ps
                          if allowed(v:=prim(cross(h,cross(root,p))))})
        own=[sum(1<<j for j,h in enumerate(fin) if not dot(v,h)) for v in vs]
        nei=[0]*len(vs);wit={}
        for i,j in combinations(range(len(vs)),2):
            if own[i]&own[j]:continue
            u=cross(vs[i],vs[j])
            w=sum(1<<k for k,q in enumerate(ps) if not dot(u,q))
            if w.bit_count()==1:
                nei[i]|=1<<j;nei[j]|=1<<i;wit[i,j]=w
        by=[sum(1<<i for i,h in enumerate(own) if h>>j&1) for j in range(len(fin))]
        def dfs(ch,can,rem,ws):
            nonlocal total
            total+=1
            left=t-len(ch)
            if not left:
                if not rem and (ws&((1<<n)-1))==(1<<n)-1:return tuple(vs[i] for i in ch)
                return
            if can.bit_count()<left or rem.bit_count()<left:return
            for i in bits(min((can&by[j] for j in bits(rem)),key=int.bit_count)):
                w=ws
                for j in ch:w|=wit[min(i,j),max(i,j)]
                a=dfs(ch+[i],can&nei[i],rem^own[i],w)
                if a:return a
        ans=dfs([0],nei[0],((1<<len(fin))-1)^own[0],0)
        if ans:return len(anchors),total,ans
    return len(anchors),total,None

dead={8:set(),9:set()};counts=Counter()
for n,cat in [(8,rd),(9,bd)]:
    for i,e in enumerate(cat):
        ps=rigid(n,e)
        if ps is None:continue
        if not ps:
            counts[n,"inconsistent"]+=1;dead[n].add(i);continue
        f,h=lines(n,ps)
        if len(f)==17-n:
            cells,stats,ans=single_owner(n,ps,f,h)
            print("single-owner",n,i,"finite secants",len(f),"exceptional root cells",cells,
                  "DFS nodes",stats[0],"compatible tuples before safety",stats[1],"solution",ans)
            status="one owner per secant"
        else:
            assert len(f)>17-n
            _,_,ans=double_owner(n,ps,f,h);status="forced double owner"
        counts[n,status]+=1
        if ans is None:dead[n].add(i)
        else:print("REAL SURVIVOR",n,i,"base points then p",ps,"opposite points/parametrization",ans)
live=[j for j,(r,b) in enumerate(jobs) if r not in dead[8] and b not in dead[9]]
print("rigid systems in the 597-pair catalog",sorted(counts.items()))
print("excluded dictionary indices",[(n,sorted(inds)) for n,inds in dead.items()])
print("597 incidence-SAT pairs: excluded by rigid coordinates",597-len(live),"other pairs",len(live))
```
