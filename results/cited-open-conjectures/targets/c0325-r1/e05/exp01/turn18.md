```python
# Full one-parameter completion, including fibers where a pair of projected
# candidates acquires an extra incidence. Integer Kronecker substitution is
# used only to multiply polynomials: the coefficient bound below guarantees
# exact signed-digit decoding before any zero test or factorization.
import base64,zlib,hashlib
from itertools import accumulate,combinations
from functools import reduce,lru_cache
from collections import Counter
from math import gcd
from time import monotonic
import sympy as sp
from sympy.polys.rings import ring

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
dr={5,16,23,31,35,36,38,39,45,33,32,41,46}
db={0,1,3,4,6,7,8,9,10,11,12,13,21,22,23,26,33,35,43,44,45,47,48,49,51,52,54,55,57,61,71,76,78,82,83,84,85,86,87,88,89,92,25,31,24,36,37,38,39,41,62,64,70,90,58,50,53,59,81,93}
sector=set(map(int,"7 11 18 19 24 27 30 36 37 39 44 51 53 110 128 135 137 145 149 156 157 162 164 165 168 174 175 177 182 190 194 201 202 207 210 213 219 220 222 227 229 231 233 235 240 242 246 248 254 256 351 353 355 356 378 380 382 383 451 453 470 472 484 486 541 543 546 548 556 560 567 568 573 576 579 585 586 588 593".split()))
live={k for k,(i,j) in enumerate(jobs) if i not in dr and j not in db and k not in sector}
assert len(live)==60
# Complement of the unfinished ids in turn 14.
hard=set(map(int,"0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 28 29 31 32 33 34 35 36 37 38 39 40 41 42 43 44 47 48 49 50 51 52 53 55 56 57 58 59 60 61 62 66 67 68 69 70 72 73 74 75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99 100 101 102 103 107 108 134 136 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159 160 161 162 163 164 165 166 167 169 170 171 172 173 174 175 176 177 178 179 180 181 182 183 184 185 186 187 188 189 190 191 192 193 194 195 196 197 198 199 200 201 202 203 204 205 206 207 208 209 210 211 212 214 215 216 217 218 219 220 221 222 223 224 225 226 227 228 229 230 231 232 233 234 235 236 237 238 239 240 241 242 243 244 245 246 247 248 250 254 255 256 259 260 261 262 263 264 265 266 267 268 269 272 275 276 277 278 279 280 281 282 283 284 285 286 287 288 289 290 291 292 293 294 295 296 297 298 299 300 301 302 303 304 305 306 307 308 309 310 311 312 313 314 315 316 317 318 319 320 321 322 323 324 325 326 327 328 329 330 331 332 333 339 340 341 342 343 344 345 346 347 349 350 351 352 353 354 355 356 357 358 359 362 363 364 365 366 367 368 369 370 371 372 373 374 375 376 377 378 379 380 381 382 383 384 385 386 388 389 390 391 392 393 398 399 400 401 402 403 404 405 406 407 408 409 410 411 412 413 416 417 418 421 422 423 424 426 428 429 430 431 433 434 435 436 437 438 440 441 442 443 444 445 447 448 449 450 451 452 453 454 455 456 460 461 462 465 466 467 470 471 472 473 474 479 480 481 482 483 484 485 486 487 488 489 490 491 492 493 494 495 496 497 498 499 500 501 503 504 505 506 507 508 509 510 511 512 513 514 515 516 517 518 519 520 521 522 523 524 525 526 527 528 529 530 531 532 536 542 543 544 547 550 552 553 554 555 558 559 560 561 563 565 566 567 574 581 582 583 584 585 587 588 589 590 591 592 593".split()))
assert len(hard)==478
live&=hard
print("joint residual before this test",len(live),sorted(live),flush=True)

def bits(u):
    while u:
        v=u&-u;yield v.bit_length()-1;u^=v
def cr(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
R,t=ring('t',sp.ZZ)
X=sp.Symbol("x")
def norm(v):
    g=reduce(lambda a,b:a.gcd(b),v)
    if not g:return v
    w=tuple(q.exquo(g) for q in v)
    return w if next(q for q in w if q).LC>0 else tuple(-q for q in w)
def plan(n,e):
    dp={};N=n+1;full=(1<<N)-1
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
def coords(n,e,rec):
    _,fr,order=rec;o,z=R.one,R.zero;ps=[None]*(n+1)
    for i,p in zip(fr,[(o,z,z),(z,o,z),(z,z,o),(o,o,o)]):ps[i]=p
    for i,ls in order:
        if len(ls)==1:
            a,b=ls[0];ps[i]=tuple(u+t*v for u,v in zip(ps[a],ps[b]))
        else:
            h,k=(cr(ps[a],ps[b]) for a,b in ls);ps[i]=norm(cr(h,k))
    F=[];P=[]
    for i,j in combinations(range(n+1),2):
        u=(1<<i)|(1<<j)
        m=next((m for m in e if (u&m)==u),u)
        if list(bits(m))[:2]!=[i,j]:continue
        (P if m>>n else F).append((m,norm(cr(ps[i],ps[j]))))
    return ps,F,P

@lru_cache(None)
def fac(q):
    if len(q)<2:return ()
    if len(q)==2:return (q,)
    if not q[0]:return tuple(set(((0,1),)+fac(q[1:])))
    for r in (1,-1,2,-2):
        v=[];y=0
        for c in reversed(q):y=y*r+c;v.append(y)
        if not y:return tuple(set(((-r,1),)+fac(tuple(reversed(v[:-1])))))
    f=sp.Poly.from_list(q[::-1],X,domain=sp.ZZ)
    return tuple(tuple(map(int,reversed(g.all_coeffs()))) for g,_ in f.factor_list()[1])

def chart(n,e,ps,F,P,root):
    # Every other point lies on a finite secant not containing the root,
    # and on the join of the root to some base point (possibly p).
    def banned(v):return not any(v) or any(not dot(h,v) for _,h in P)
    if banned(root):return 0,0,None
    cand=set()
    for _,h in F:
        if not dot(h,root):continue
        for a in ps:
            if not dot(h,a):continue
            u=norm(cr(h,cr(root,a)))
            if not banned(u):cand.add(u)
    cand.discard(root)
    vs=[root]+sorted(cand,key=str);nv=len(vs)
    vv=ps+[h for _,h in F+P]+vs
    size=max(sum(abs(int(c)) for c in q.values()) for v in vv for q in v)
    K=(12*size**3+1).bit_length()+2;D=1<<K;half=D>>1
    def enc(v):return tuple(sum(int(c)<<(K*i) for (i,),c in q.items()) for q in v)
    a=list(map(enc,ps));f=[enc(h) for _,h in F];p=[enc(h) for _,h in P];v=list(map(enc,vs))
    ix={}
    @lru_cache(None)
    def zero(h):
        if not h:return -1
        h=abs(h);q=[]
        while h:
            c=((h+half)&(D-1))-half;q.append(c);h=(h-c)>>K
        g=gcd(*q);q=tuple(c//g for c in q)
        assert q[-1]>0
        u=0
        for poly in fac(q):
            if poly not in ix:ix[poly]=1<<(len(ix)+1)
            u|=ix[poly]
        return u
    valid=-1
    for i,j,k in combinations(range(n+1),3):
        m=(1<<i)|(1<<j)|(1<<k);z=zero(dot(cr(a[i],a[j]),a[k]))
        valid&=z if any((l&m)==m for l in e) else ~z
    allowed=[];ow=[]
    for q in v:
        u=valid
        for h in p:u&=~zero(dot(q,h))
        allowed.append(u)
        ow.append([zero(dot(q,h)) for h in f])
    valid&=allowed[0]
    if not valid:return 0,0,None
    # Pair can be used only if its join has exactly one base point.
    # Record which base point: it is its precise unsafe witness.
    edges=[]
    for i,j in combinations(range(nv),2):
        u=allowed[i]&allowed[j]&valid
        if not u or any(x==-1 and y==-1 for x,y in zip(ow[i],ow[j])):continue
        h=cr(v[i],v[j])
        if not any(h):continue
        ds=[dot(h,a[k]) for k in range(n+1)]
        if ds.count(0)>=2:continue
        w=[zero(c)&u for c in ds]
        one=two=0
        for z in w:two|=one&z;one|=z
        one&=~two
        if one:edges.append((i,j,one,[z&one for z in w]))
    stat=nodes=0;wanted=(1<<n)-1;total=(1<<len(f))-1
    for cell in bits(valid&((1<<(len(ix)+1))-1)):
        bit=1<<cell
        if timeup():raise TimeoutError
        ok=[sum(1<<j for j,z in enumerate(ls) if z&bit) for ls in ow]
        adj=[0]*nv;ws={};possible=0
        for i,j,good,w in edges:
            if good&bit and not ok[i]&ok[j]:
                k=next(k for k,z in enumerate(w) if z&bit)
                adj[i]|=1<<j;adj[j]|=1<<i;ws[i,j]=ws[j,i]=1<<k;possible|=1<<k
        stat+=1
        if possible&wanted!=wanted:continue
        by=[sum(1<<i for i,m in enumerate(ok) if m>>j&1) for j in range(len(f))]
        def dfs(ch,can,rem,hit):
            nonlocal nodes
            nodes+=1
            left=17-n-len(ch)
            if not left:return ch if not rem and (hit&wanted)==wanted else None
            if rem.bit_count()<left or can.bit_count()<left:return
            for i in bits(min((can&by[j] for j in bits(rem)),key=int.bit_count)):
                w=hit
                for j in ch:w|=ws[i,j]
                z=dfs(ch+[i],can&adj[i],rem^ok[i],w)
                if z:return z
        ans=dfs([0],adj[0],total^ok[0],0)
        if ans:
            par=next((f for f,b in ix.items() if b==bit),"generic")
            return stat,nodes,(par,ps,[vs[i] for i in ans])
    return stat,nodes,None

start=monotonic()
def timeup():return monotonic()-start>252
items=[]
for n,cat in [(8,rd),(9,bd)]:
    counts=Counter(jobs[k][n-8] for k in live)
    for i,c in counts.items():
        rec=plan(n,cat[i])
        if rec:
            ps,F,P=coords(n,cat[i],rec)
            if len(F)>17-n:items.append((-c,n,i,cat[i],ps,F,P))
print("one-parameter forced roots, by coverage",[(n,i,-c) for c,n,i,*_ in sorted(items)],flush=True)
for _,n,i,e,ps,F,P in sorted(items):
    if not any(jobs[k][n-8]==i for k in live):continue
    roots={norm(cr(h,k)) for (u,h),(v,k) in combinations(F,2) if not u&v}
    cells=nodes=0;ans=None;done=0
    try:
        for root in sorted(roots,key=str):
            if timeup():raise TimeoutError
            c,z,ans=chart(n,e,ps,F,P,root);cells+=c;nodes+=z;done+=1
            if ans:break
    except TimeoutError:
        print("incomplete",n,i,done,"of",len(roots));break
    print("base",n,i,"root charts",done,"parameter cells",cells,"clique nodes",nodes,"survivor",ans,flush=True)
    if ans:break
    live={k for k in live if jobs[k][n-8]!=i}
print("remaining job IDs and dictionary indices:",[(k,*jobs[k]) for k in sorted(live)])
print("remaining dictionary rows:",[(n,i,cat[i]) for n,cat in [(8,rd),(9,bd)] for i in sorted({jobs[k][n-8] for k in live})])
```
