```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd,isqrt,prod
import base64,zlib,time
import sympy as sy

# Revisit the 417 residual patterns. A proper generator divisor R satisfies
# mR=P+T. At every denominator prime, the formal group is a subgroup:
# the denominator square-root of x(R) divides that of x(P+T). This makes
# the saturation search exact without the previous height-box cutoff.
blob='c-kG5L2Mh>5kRqAMeEwJsitkLwrHfb0g_8&w7nQ;5V`QBJrxCdEb0OUdg&o85ag27n*Tq|l}uGja#KsTZ0<^QW5r2Cs&*qOrnyT}HYM8$Da)<w$QDU4wxp;Qmt0C*X_q^t3w#XlFY{;S&3{vrFx7W+-$n$T&BRz|jrzbzW%p$g0EuQp$c(zf38i_6Mf~f<BK3S|P)Q|yp3O$RJ{akwmdJu%?s6m;m{!l<+&==UuKi)tyq$u`Ux}(FFRkonP=w!`AA{tiwL@b`=5s#NIFmRRV8Y^<(YJzy&JV~gfiK_x{>DSM3Bg}nxrmbZlzMKHTCqWo$j%_`PP=Lo;FeH@B3WneZVb}Thb*212d=KEbv{t6X02q9x3T}<7_IKltobUU6XDo7yRrm-%1{WZ^gTY+ltXjPS3;7ZSW4nB0YK!LR4?iyFK3Dw5i=)J!8=Pz;$0#Q0?~iS;E!|^a4Xa)YyH0XV9G;+;2?UKff!Q<_?klDJ^e6+*1d-q5^+|_LMyKh@Yes+bFB#A3W3m82}R#e_gvzx-EVLy71Zu4c_rQW-DvFL4Sk#&na9~&qbZcnTsC9suxIbme@MQR@dO?a)wu8xM<3&32);!f*`mMROno)!L@pi(yZA^}yD~{uw{uNySDSSvjSM%FpBhbGYG-jcqYk&ml$YkG^aBix_?%>L8Oe9I@DtXZ&ZAvu@~7(=7%K(ZnK*~1+!xs2eK1{m-hQ&9%tbob%yvH*8vm8Xp4b?F{<3&J=&OF`3#-g5>F5VIvJ#K^IHLL>hx~GJ`NlZ3oz0S&2iY1IzVBC79EYPN8`0*e(q?{WmE#46lk4Jn<)0{=)0wf@JVIeR*6gLg@*buSSQ+ckX2Bd9wlbWFA{|A3QN8NA!M%g&yjB5eKa1-@EPadVa|Ka(i9w%gby3_2K`zTN0Hce6g<eyHa$fRz*i5SFUpHIr&oy!A7;W*`7uDUUfq@PNdrgF+CN`f+1U)j)uyK+pephQ@T#ptt_A-HDuPN??RBM6H7^jQ^>?gtD33Q)ZG^>bsq-t;F3vFap%Bt7ic*Y*RR~$J3M(<+I-W2sfyIij<HB#;6<+=oZ>o0QL-5}FH-`oD1`w#UVf6iak9x7v=Y6dkY_ci-p>P5vke#KcU6@C@a_pU?j%|MnVFkfgl(MF0r=1xp+K7Dn>H!zoidCzG`H|G1c+8&&8(K<aQl(R5AVsP@7vMwD9LrH==zb!9BLia0u0*$Y)Hd3BwawGw6VxQ@Iq{Y%{?==U-I(ac2krNNE31zi@jiiN))Y{<ILSpa8q=kdyUehHc_^PdvNUd@>P-3K_3G=wS3hMV3U3b}EJiaXB_|W*z`m1oMwB&MuCN7+z+&5~j-#`44iA$&NDQz+tolG2Kpy}Bjo6Xye&t9aqd&&O-IYo-!j(#dyl^>LER)Ag?m;>TqcN7PwSBrw}HnJC#-<WjRA!^eT)>Y^6FKdC;xXE42tlwy_Zb{c;h9JkPn4A6aE<p_0kNJSsCsx=4{+1$Iethk+(GZ8B<BK6nEV;+;E-~wU_w};mUbvsr+G*|7GR8aE#GVhNSDt-x><O&9*MoXiu;(zLbTAYG`Kjo=F1D&E108ZCI9v7BN{z<H7x^$ai}^s?X2glH$<9Do{K$DD>^qyEg2S70g`r!$_9yB_vmnTQH~}jEPN2Hhdf~gfpIc8taE=?%M7l*<j2nL9^1Fy#jL@YB-8smD$zeFj*7T?$J!dcBy^7S?Phbt>-7HSVAtq3W936pTLAyBXH7lI$rQ3+P6~@`Nv`}%rIp*$u5~Rx<B`}R%ikLOLtJoWzz1qM+h^yIinuxE}^qa8PBkLAovL$KwRE*3r&sb9GQ|}0++Y|A0tSvm7(h9mQ$RU6gfwhV>HZ=Wg8?D+|5jy%sYijrD*Y|8p-L!rbedrsU4ygQQ6sO=RY1_Nj%*G^lA4>x%dTA23ls~WL-0*@VwnRDVo+&mCJ`<)PMC+t7<v>RjABn}DPz0xpTzl2Uys^p41Y%NKwIJ#!y-wU2U;e*GtJ(r8J>k@L%MB-~4pxB+X?=P;;`5l=gkC8fFd6j~uN%CqKf<oCTN=n0lunjxp{Sl{NkjKCoji-sI&V{b*Daj*AE5}D8U'
last=n=k=0;ss=set()
for b in zlib.decompress(base64.b85decode(blob)):
    n|=(b&127)<<k;k+=7
    if b<128:
        last+=n//4
        if n&1:ss.add(last)
        if n&2:ss.add(int(bin(last)[2:][::-1],2))
        n=k=0
sets=[tuple(i for i in range(57) if m>>i&1) for m in sorted(ss)]
assert len(sets)==417 and sum(57-J[-1] for J in sets)==722
def sq(n):return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def sp(n):return next(d for d in range(isqrt(n),0,-1) if n%(d*d)==0)
sh=defaultdict(list);models={}
for i,j,k in combinations(range(1,57),3):
    a,b=k*(j-i),j*(k-i);d=sp(gcd(a,b));uv=(a//d**2,b//d**2)
    sh[uv].append((i,j,k,d));models[i,j,k]=uv,d
def norm(a,b,c,d):
    k=gcd(a,b,c,d)
    return (a//k,b//k,c//k,d//k)
def inv(M):
    a,b,c,d=M;return d,-b,-c,a
def mm(M,N):
    a,b,c,d=M;e,f,g,h=N
    return norm(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def size(M):
    a,b,c,d=M
    return max(abs(a)+abs(b),abs(c)+abs(d),abs(d)+abs(b),abs(c)+abs(a))
def ev(M,x):
    a,b,c,d=M;n,k=(1,0) if x is None else (x.numerator,x.denominator)
    u,v=a*n+b*k,c*n+d*k
    return F(u,v) if v else None
@lru_cache(None)
def four(A):
    h=A[0];i,j,k=(v-h for v in A[1:]);uv,d=models[i,j,k]
    w=j*k-uv[0]*d*d
    return uv,norm(w,-h*w-i*j*k,d*d,-h*d*d)
R=[];freq=Counter()
for J in sets:
    bkt=defaultdict(list)
    for A in combinations(J,4):bkt[four(A)[0]].append(A)
    rep={uv:(ls[0],ls[1]) for uv,ls in bkt.items() if len(ls)>1}
    freq.update(rep.keys());R.append(rep)

@lru_cache(None)
def primes(n):return tuple(map(int,sy.factorint(abs(n))))
@lru_cache(None)
def divs(n):
    D=[1]
    for p in primes(n):D += [p*x for x in D]
    return D
@lru_cache(None)
def tab(p,k):
    M=p**k;sqrs=bytearray(M)
    for x in range(M//2+1):sqrs[x*x%M]=1
    z=[(x*x%M,pow(x,4,M)) for x in range(M//2+1)]
    return M,sqrs,z,z[::p]
def possible(d,A,B,p,k):
    M,S,Z,V=tab(p,k);a,b,c=d%M,A%M,(B//d)%M
    return any(S[(a*y+b*x+c)%M] for x,y in Z) or any(S[(c*y+b*x+a)%M] for x,y in V)
@lru_cache(None)
def sel(A,B):
    bad=primes(2*B*(A*A-4*B))
    return [d for q in divs(B) for d in (q,-q) if not(d<0 and B//d<0 and (A<=0 or A*A<4*B))
       and all(possible(d,A,B,p,k) for p in bad for k in
               ((2,3,4,5,6,7,9,11) if p==2 else (1,2,3) if p<=13 else (1,2)))]
def bounds(u,v):
    w=v-u;lo=1
    for p in primes(2*u*v*w):
        mod=1;ls=[0]
        while ls:
            M=mod*p
            ls=[t for x in ls for t in range(x,M,mod)
                if (t*t+u*w)**2%M==0 and 4*t*(t+u)*(t-w)%M==0]
            mod=M
        lo*=mod//p
    return lo,max((1+u*w)**2,4*(1+u)*(1+w))
def dh(z,u,w):
    x,b=z.numerator,z.denominator
    for _ in range(3):
        x,b=(x*x+u*w*b*b)**2,4*x*b*(x+u*b)*(x-w*b);g=gcd(x,b);x//=g;b//=g
    return max(abs(x),abs(b))
def small(u,w,H,ds):
    nums=[sg*d*i*i for d in divs(u*w) for i in range(1,isqrt(H//d)+1) for sg in (-1,1)]
    for b in ds:
        if b*b>H:continue
        for a in nums:
            if gcd(a,b)!=1:continue
            n=a*(a+u*b*b)*(a-w*b*b)
            if n>0 and sq(n):yield F(a,b*b),F(isqrt(n),b**3)
def add(P,Q,es):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=sum(prod(x-e for j,e in enumerate(es) if j!=i) for i in range(3))/(2*y)
    else:m=(w-y)/(z-x)
    h=m*m+sum(es)-x-z
    return h,m*(x-h)-y
def coord(P):return P[0] if P is not None else None
def ir(x,n):return int(sy.integer_nthroot(x,n)[0])
def rank1(uv):
    u,v=uv;w=v-u;es=(-u,0,w)
    for e in es:
        a=3*e-sum(es);b=prod(e-j for j in es if e!=j)
        if len(sel(a,b))*len(sel(-2*a,a*a-4*b))==8:break
    else:return "rank bound",None
    lo,hi=bounds(u,v)
    tors={None,*[(F(e),F(0)) for e in es]}
    # Torsion is integral (Lutz-Nagell on an integral completed-square model);
    # C(T)=0 implies H(x(T))^3<=lo. With full 2-torsion orders are <=8.
    extra=[]
    for P in small(u,w,ir(lo,3),[1]):
        Q=P
        for _ in range(2,9):
            Q=add(P,Q,es)
            if Q is None:
                tors.update((P,(P[0],-P[1])));break
        else:extra.append(P)
    S=[(F(j*k,d*d)-u,F(i*j*k,d**3)) for i,j,k,d in sh[uv]]+extra
    S=[P for P in S if P not in tors]
    if not S:
        S=[P for P in small(u,w,10000,range(1,6)) if P not in tors]
    if not S:return "no nontorsion witness",None
    P=min(S,key=lambda Q:dh(Q[0],u,w))
    while True:
        hp=dh(P[0],u,w);assert hp**3>lo
        H=ir(lo**256*hp**3*hi,768)
        ds=set()
        for T in tors:
            x=coord(add(P,T,es));b=isqrt(x.denominator)
            assert b*b==x.denominator
            ds.update(map(int,sy.divisors(b)))
        poor=[Q for Q in small(u,w,H,ds) if Q not in tors and dh(Q[0],u,w)**12<=lo**4*hp**3*hi]
        if not poor:break
        Q=min(poor,key=lambda Z:dh(Z[0],u,w))
        if dh(Q[0],u,w)**3*hi*lo>=hp**3:return "height overlap",None
        P=Q
    return "certified",(P,tuple(tors),lo,hi,hp)
def roots(a,b,c):
    if a==0:
        assert b or c
        return (None,F(-c,b)) if b else (None,)
    D=b*b-4*a*c
    if not sq(D):return ()
    h=isqrt(D);return (F(-b-h,2*a),F(-b+h,2*a))
X=sy.symbols('X')
C={};status=Counter()
for uv in freq:
    why,rec=rank1(uv);status[why]+=1
    if rec:C[uv]=rec
print("Residual repeated models, certificate status, torsion-size histogram:",
      len(freq),status,Counter(len(rec[1]) for rec in C.values()),flush=True)
@lru_cache(None)
def points(uv,n):
    P,Ts,*_=C[uv];u,v=uv;es=(-u,0,v-u);R=None;out=set()
    for _ in range(n+1):
        for T in Ts:out.add(coord(add(R,T,es)))
        R=add(R,P,es)
    return out
@lru_cache(None)
def candidates(A,B):
    uv,V=four(A);uv2,W=four(B);assert uv==uv2
    P,Ts,lo,hi,hg=C[uv];M=mm(W,inv(V));a,b,c,d=M
    lim=(size(M)**3*lo*hi)**64;D=0
    while hg**(3*(D+1))<=lo**(D+1)*lim:D+=1
    n=(D+1)//2;xs=points(uv,n)
    out={x for x in xs if ev(M,x) in xs} # includes bounded equal cases
    u,v=uv;w=v-u;es=(-u,0,w);a2=u-w;a4=-u*w
    for T in Ts:
        if T is None or T[1]==0:
            if T is None:e,f,g,h=1,0,0,1
            else:
                e=int(T[0]);f=prod(e-j for j in es if e!=j)-e*e;g,h=1,-e
            out.update(roots(a*g-e*c,a*h+b*g-e*d-f*c,b*h-f*d))
        elif T[1]>0:
            # One polynomial handles both T and -T. Nonbranch torsion need
            # not act by a Möbius map; use the elliptic addition equation.
            e,k=map(int,T);den=c*X+d
            br=den*(e*X**2+(a4+2*a2*e+e*e)*X+a4*e)-(a*X+b)*(X-e)**2
            pol=sy.Poly(br**2-4*k*k*X*(X+u)*(X-w)*den**2,X)
            assert not pol.is_zero
            out.update(F(int(r.p),int(r.q)) for r in pol.ground_roots())
            out.update((F(e),None))
            if c:out.add(F(-d,c))
    return {ev(inv(V),z) for z in out}-{None},D
def realize(J,t):
    n,b=t.numerator,t.denominator
    vals=[b*i-n for i in J]
    if min(vals)<0<max(vals):return None
    scale=next(x for x in vals if x)
    if not all(sq(scale*x) for x in vals):return None
    return -scale*n,scale*b
remaining=[];cut=Counter();md=0;wins=[];use=Counter()
for J,rep in zip(sets,R):
    eligible=rep.keys()&C.keys()
    if not eligible:
        remaining.append(J);continue
    uv=min(eligible,key=lambda u:(len(C[u][1]),-freq[u],u));A,B=rep[uv]
    cand,D=candidates(A,B);md=max(md,D);use[uv]+=1
    for t in cand:
        rec=realize(J,t)
        if rec is not None:
            a,q=rec
            hits=[i for i in range(57) if sq(a+q*i)]
            wins.append((J,uv,A,B,t,a,q,hits))
    cut[len(C[uv][1])]+=1
print("Additional tested anchored patterns by torsion size:",cut,"models used",len(use),"largest D",md)
print("Actual 13-hit certificates:",wins)
print("Remaining (anchored,placed,up to reflection):",len(remaining),sum(57-J[-1] for J in remaining),
      len({min(J,tuple(J[-1]-i for i in reversed(J))) for J in remaining}))
print("Top new rank-one certificates (model, residual support, G, torsion size, lo, hi):",
      [(uv,freq[uv],C[uv][0],len(C[uv][1]),*C[uv][2:4]) for uv in sorted(C,key=lambda uv:-freq[uv])[:8]])
miss=[(1,53,54),(4,47,51),(4,33,37),(5,38,43),(2,43,45),(12,41,53),(2,29,31),(3,29,32),
      (3,41,44),(1,31,32),(19,29,48),(3,37,40),(1,44,45),(4,41,45),(6,41,47),(13,34,47),
      (3,43,46),(23,31,54),(12,31,43),(1,47,48),(17,19,36),(24,29,53),(5,41,46),(23,24,47),
      (8,37,45),(19,28,47)]
def four_ok(J):
    for h,i,j,k in combinations(J,4):
        z=i-h,j-h,k-h;d=gcd(*z)
        if tuple(x//d for x in z) in miss:return False
    return True
W=[J for J in remaining if four_ok(J)]
print("Remaining with every four-subset positively witnessed (anchored,placed):",len(W),sum(57-J[-1] for J in W))
print("Unresolved all-four-witnessed patterns (one integer bitmask per set):",[sum(1<<j for j in J) for J in W])
```
