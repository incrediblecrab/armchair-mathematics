```python
from math import gcd, isqrt
from fractions import Fraction
import base64, json, zlib

blob = r"""c-mE%363Qx3`8$PNnm3GXBqYVuQ4z9OZuzS>MAD*Uc%uZ|NC!v`<u2~@Z-(@wa3Drr`c*Y-d5|Y4SuXyv83MnvFx_kZ5E65HlmHub~UoQw~=ksm)&*d*lpAelKoEe*(`syWm%jy`f2;KeDM19=<Aa#+1n&SoPX94O4q+)IM<)ApW3A?@iuP)-U-RgV=a09)|&cUySWnbwd~Q7eOUNTw$1N3k72$}dJM$>93(@&68{+Fe#aQaG-X=VWaH-6+9{`>n;4#C@c=t1WYhH+m$k?Xi}Lz#g6y-c(V`w6RGh+ZBjA^Ljzt*$Bvb|=?^`Pw_HKFFq>A|%t-p8d$&T1T&)>|umy%a3o>OH6G9#AUTJMLx{U&WTE0!G!bswJORu0yAKcxvCgnSGRW|L@xa4kPiMn%foK<yVlUMzO=7yd%w+v@5L!X4x_->XBwD*N#_#k|e-7|w17sHz}eV-k^5bUP}{`;?JGK!_)DSu8GQ#)Ze*wk8J)57(zGukWNX9I!iWl<$<9si4JA8AjsLV)^0(cVU(d{yfIby|-$KZ}~nJ<%meFn8wEWP~TWx=|`NxKb)RF$Jko!$m;=Oea`Z1=H?AwsY-8H<>#Q@H|=33Z<Kwhr{dK2ZG<_6a3gbTbuG6XyB@zlQWq;NQaRk0c<or$MeD4M@8;7Ec>{%bvjOC)JAvXcx4c;CsfzgkD<;J9B(pj{&g@5x;?Z+WvNLV*v(@nIfBbj(Bu|{EBE<?yM|S$*hv3w@05W&=*(T3t9+-4d<;gL0<06Czdcz{4(;qdXhit_;`%uxvb`x-RO48TjObwLY`Q67n^`P$Vwygv4I7{VnvP3Yk`s`agMsAMzPvYm02j*vAY#Z)%9ZC`ACJ$%XP|d+F=|6UAuBj8tedILXDpyz@dTfY`wowVnNae@uGl0!Gzqp`f=E{Iczz$3@Gme?6u$^rwSCUOpBT1n4^9ReUBQ;K}YYNev5PNjO1W1d(bH<+g&>V!tRwh?}po{lla_`*u0tq;ET#5a_63&4$$sfoN9w@I3^S%IS{&e4>T!*CZJ~d`2StqZHWI3U*ODBEZZgY_8k*aPdJGJbD2#DysaaIRmHmSF-aRTo|3-rzELEjuAfmJp@-@u|ftnuC`d*R==;b>9;RPfQh<-<-3&LP%0ED3>a)~7Vt)N?3Nkj>*r2BG#_Lso6x=_fSaaC4Jj*lJMdezzTG5JOq7rePG!BZ}OIZt0@cPN7EMS9H)KzE<&MB>fOOD2;H%#+pCOyV$f=<eW^0v3jbLW7in)>F8C8k@R|7L4h`e1yT-8g@cB(98P)ebfS)PM^LWJPY!34N%b)>NHhriF)hEMZMXB-27NJ8lX<LSwN08J+$kmIQMQE?TqA{DIvj0u#PgJ<z*&aMfvv@sn?y0oV6iBUFwA>M=N;ull98rjz=I>Q`>fkROM^8|9Vc@_GJv}~RX-h(Xk|~3Ha7H6Gf@VzjF^g`VF3k6oCn5!R#ToqUtdn7NL^D9qM@&r#$Rj*ewDxocny*dtwB?J3_){Bx&jz>hfJEfi_T(Y@d|?RL-lA(@=Pm30z)`URn}l>i3$kL0%)9CKUfihh|T1p_v~y$5WPy;1O;9~32ChNk<bsnjv8QhQcRDKf+I!1+d;oFZ!{+Hl2kK+T$%@Vq(fkdB#`1f98EVty}{m6!Zb6a?HtFv)FDI%H3aY{EKMu@nkpwXc<lt_yn>UzIXsp52|h<iLCyIY_Cly0Kpv#Pr2NRt6k**}aBUp1oddsZ<BLDL0*QIRYM0Z<z;w|q6@l#pNBG)s5mYlc$lPW$8+9NNZ|{aCEbjh&CC$h34Pab}a_?65Skx${=8DIr%Y>S|t@5UdV^`~ymGi1LU68mXc-d7t9C-;(0hz~6(k0OCssPF3Q=U;~+@<++QHiTlvUmWsvzwh;(U`gpFn>$5fSay>6PQL2Vg^?Z*tM)!NCjj#WlRMKcX88Tw4ItFlAk7O0q|T2q=R^}NI-Fhp}72|s6uScE380MuC=4?M%76Kc))pp-6qBLyh3r?Ea5}iJ9T#fW6?DlpdV%z83z^KdrdoSHyOc8nCq8p1xN;*#4>Or!>eW{2-p{0AZ9$YOGy3q>FlD3F*OFxE^jb1APj_}YMGs7T!l~+_yj^Zu>;HMze%-`BNNS1LtGKvK|WLR*TiVVI7`7@Y_RA-#wP<1N)<wNR7i;89D*!n37nqILxHB>4xDpQJW&e*P}JSYa4_f*+ueT>AdyDTNO2=R)+Ph|-!!)nqqOb4zDo$e@de4_x*!>v8s!uTibaO&Zo`}$v2$Jk(4?2VpoNNQG69Fvx=R<}eZ)=Smq(DiOk{?|)MtV%y|o!&HC};G;%le~l6%nnmVn6@BpIh2LIj8m_kh9<nXE-Ye{B(@Q4rl$ArNt6XN2L-5EsFC+-6NT4KyX%GEmzk1c1xk0sTAfO@f(V{EZ$p5i}e4%?O_9dVHicyPBnhK~VjQP;H|d=i2%skwC8DXy|T4np94g{$d$DiQ7Mgm{Qq`fou0#$SbHM?tsArBh!rPPCFz_uUUg~Bo1vEB_ViE_Qfugor&CZZ;(PnJ|eB)K7ysZCNMKrL6$awjg!-_qR<zfztQW3{4qhN_q);0LYGKbQqLSA_NfmOTF|!xogyE(wH%GX3*YZ5Tuz|}aei*KDD%+$cYxsi`jGTlO9N>M4JdUa+LVa6#3CUn1=6I%xERFzzIlE=Fug5Ex+$Q64p0FV)Q9vE+lc(>rLKDrR~mgI;l9vES*UxiL?)-Tqq`?sQ{2gf)CH2+t7<ZQ;bZ^2XS>Ybj|H$oFk`*G0$kXM&v`eUsE25OYbx6NC4J1`7SQxbgB^->{%n3NDe3wCkoC4{po`k{ouOTk@m<|DMUdq?r0#~OSa%2toI?95Yf(**z66XY)$f-qCOEvR4?XbBs7H2Pz$u#s6-@$#NWut|V4HgbNj|%VLL(x}kY{YnFS>MS@Iqv|(5NK*xs$dV=ik5o0s5Y8L;"""
records = json.loads(zlib.decompress(base64.b85decode(blob)))
Wmap = {13:(23,17,12,9), 29:(1003,457,432,197),
        61:(1431426452985051,420374148116525,512196468814780,150419292445865),
        109:(38059147783,8063116965,11778837624,2495435421)}
assert len(records) == 160
assert all(max(map(abs,row[2:])) < 2**75 for row in records)
assert all(max(w) < 2**75 for w in Wmap.values())

# Dyadic interval arithmetic, with directed integer rounding at both ends.
S = 2**768
def c(n): return (S*n,S*n)
def neg(x): return (-x[1],-x[0])
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def scale(x,n): return (x[0]*n,x[1]*n) if n>=0 else neg(scale(x,-n))
def over(x,n): return (x[0]//n,-(-x[1]//n))
def mul(x,y):
    v=[a*b for a in x for b in y]
    return (min(v)//S,-(-max(v)//S))
def div(x,y):
    assert y[0]>0
    return mul(x,(S*S//y[1],-(-S*S//y[0])))
def sqrtI(x): return (isqrt(x[0]*S),isqrt(x[1]*S)+1)
def atan_small(x):
    assert 0<=x[0]<=x[1]<S//2
    x2=mul(x,x); term=x; total=c(0)
    for n in range(400):
        u=over(term,2*n+1)
        total=add(total,neg(u) if n%2 else u)
        term=mul(term,x2)
        if term[1]<=2:
            return (total[0]-2,total[1]+2)
    raise ArithmeticError("atan series did not terminate")
pi=add(scale(atan_small(over(c(1),5)),16),scale(atan_small(over(c(1),239)),-4))
assert 3*S<pi[0]<=pi[1]<4*S
def angle(v):
    # arg(v(it))/pi modulo 1; h maps to (1-sqrt(k))/2.
    a,b,e,f=v
    if a==b==0: return over(c(1),2)
    if e==f==0: return c(0)
    X=add(c(a),scale(hc,b)); Y=mul(t,add(c(e),scale(hc,f)))
    assert X[0]*X[1]>0 and Y[0]*Y[1]>0
    sign=(1 if X[0]*Y[0]>0 else -1)
    if X[0]<0: X=neg(X)
    if Y[0]<0: Y=neg(Y)
    flip=Y[0]>X[0]
    z=div(X,Y) if flip else div(Y,X)
    small=div(z,add(c(1),sqrtI(add(c(1),mul(z,z)))))
    ang=scale(atan_small(small),2)
    if flip: ang=add(over(pi,2),neg(ang))
    return scale(div(ang,pi),sign)

# Baker-Wuestholz for the nonzero principal-log form
# b log(omega) + log(beta) + 2m log(-1), reduced to |Im|<=pi.
# D<=8, n<=3, all modified logarithmic heights <1000:
# each integral W or representative has conjugates <2^82, and
# omega=W(it)/W(-it), beta=-i*v(it)/v(-it).
# The explicit constant times the heights is <10^35; B<=b+2.
# W(real)>2 gives |Lambda|<=pi*W(real)^(-2b), hence b<10^40.
B=10**40
assert 18*24*3**4*256**5*5*1000**3 < 10**35
allsol=set()
pending=[]
for k,W in Wmap.items():
    u=isqrt(k*S*S); root2=(u,u+1)
    t=sqrtI(root2); hc=over(add(c(1),neg(root2)),2)
    alpha=angle(W)
    n=sum(alpha); den=2*S
    A0,A,Q0,Q=1,0,0,1
    # Use the ordinary convergent recurrence, including the integer part.
    A0,A,Q0,Q=0,1,1,0
    while Q<2**180:
        j,r=divmod(n,den); n,den=den,r
        A0,A=A,j*A+A0; Q0,Q=Q,j*Q+Q0
    assert 2**180<=Q<2**220 and gcd(A,Q)==1
    assert 8*B*max(abs(Q*a-A*S) for a in alpha)<S
    print("ANGLE_APPROX",k,A,Q,flush=True)
    inv=pow(A,-1,Q)
    m=(k-1)//4
    def qm(x,y):
        a,b=x; e,f=y
        return (a*e+m*b*f,a*f+b*e+b*f)
    def qa(x,y): return tuple(a+b for a,b in zip(x,y))
    def ring(v,w):
        a,b=v[:2],v[2:]; e,f=w[:2],w[2:]
        return qa(qm(a,e),qm((-1,2),qm(b,f)))+qa(qm(a,f),qm(b,e))
    res=[]
    for j,d,*v in records:
        if j!=k: continue
        eta=add(angle(v),neg(over(c(1),4)))
        K=(Q*sum(eta)+S)//(2*S)
        assert 8*max(abs(K*S-Q*e) for e in eta)<5*S
        # For b>=128, Q*||b*alpha+eta|| <= Q*W(real)^(-2b)/2 < 1/8.
        # Hence b*A + K == 0 mod Q, as the total error is < 1.
        residual=(-K*inv)%Q
        if residual<=B: res.append(residual)
        if 128<=residual<=B: pending.append((k,d,v,residual))
        w=tuple(v)
        for b in range(128):
            a0,a1,f0,f1=w
            if a0*f1==a1*f0 and (f0 or f1):
                ratio=Fraction(a0,f0) if f0 else Fraction(a1,f1)
                p,q=ratio.numerator,ratio.denominator
                if p>0 and gcd(p,k*q)==1 and p**4-k*q**4==d:
                    allsol.add((k,d,p,q))
            w=ring(w,W)
    print("RESIDUALS_AT_MOST_B",k,sorted(res),flush=True)
print("UNRESOLVED_LARGE_EXPONENTS",pending)
seeds={(k,x**4-k*y**4,x,y) for k in Wmap for x in range(1,17) for y in range(1,5)
       if gcd(x,k*y)==1 and 0<abs(x**4-k*y**4)<=512 and
       isqrt(abs(x**4-k*y**4))**2!=abs(x**4-k*y**4)}
print("MISSING_SEEDS",sorted(seeds-allsol),"NEW",sorted(allsol-seeds))
print("POSITIVE_PRIMITIVE",sorted(allsol))
for k,d,p,q in sorted(allsol):
    if q<2: continue
    q1=pow(p,-1,q); p1=(p*q1-1)//q
    conv=(p+p1)**4<k*(q+q1)**4 and k*(2*q-q1)**4<(2*p-p1)**4
    M,C=sorted((p**4,k*q**4)); P=abs(d)*p*k*q
    print("SCORE",(k,d,p,q),"convergent",conv,"M,P",M,P,
          "Rmin,Rmax",str(Fraction(M*M,P**3)),str(Fraction(C*C,P**3)))
    if M*M>P**3:
        L,T,U=(2*p*q-1)**4,k*(2*q*q)**4,(2*p*q+1)**4
        assert L<T<U and isqrt(isqrt(k))**4!=k
        print("WIN",(4,k,p,q,d,M,P),M*M-P**3,(L,T,U))
```
