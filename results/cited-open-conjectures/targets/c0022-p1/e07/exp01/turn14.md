```python
from fractions import Fraction as F
from math import gcd
from collections import Counter

# Exhaust the rational-beta, Q-first branch at k<=4096, WITHOUT the
# restriction m1<k from turn 12. This includes primitive nonbipartite
# graphs. No vertex-count cap. Rational beta>2 forces integer adjacency
# eigenvalues by the order/Galois argument of turn 12. Their d positive
# consecutive gaps satisfy the same Leonard recurrence as the dual gaps.
#
# For beta=p/r in lowest terms, r^min(j-1,d-j) divides primal gap j.
# If j has L terms available on each side, the width of those 2L+1
# gaps is W_L*gap_j, W_L=1+sum_{h=1}^L(q^h+q^-h). Thus the middle
# two integer gaps have short exhaustive ranges even with large k.
K=4096
stats=Counter()
roots_seen=set()
dims=set()
hits=[]
post_terminal=[]

def W(beta,L):
    h0,h1=F(2),beta
    total=F(1)
    for _ in range(L):
        total+=h1
        h0,h1=h1,beta*h1-h0
    return total

def ceiling(n,d):
    return -((-n)//d)

def screen(d,p,r,center,right,bd):
    beta=F(p,r)
    L=(d-1)//2
    G=[0]*d
    G[L:L+2]=center,right
    for i in range(L-1,-1,-1):
        a,b=divmod(p*G[i+1]-r*G[i+2],r)
        if b or a<=0: return
        G[i]=a
    for i in range(L+2,d):
        a,b=divmod(p*G[i-1]-r*G[i-2],r)
        if b or a<=0: return
        G[i]=a
    width=sum(G)
    if width>2*K: return
    stats["spectra up to translation"]+=1
    dims.add(d)
    roots_seen.add((p,r))
    # theta1=k-G[0]. A hit requires strict lower bound lo<t
    # and terminal bound g_d<=sqrt(1+t)<=2, hence t<=hi.
    ln,ld,hn,hd,A,B=bd
    assert hn<hd
    kmin=max(3,ceiling(width,2),G[0]+1)
    kmax=min(K,((G[0]-1)*hd-hn)//(hd-hn))
    for k in range(kmin,kmax+1):
        u=k-G[0]+1
        # The strict lower and weak upper bounds on t=u/b1 determine
        # the entire interval of b1 by integer divisions.
        bot=ceiling(u*hd,hn)
        top=min(k-1,(u*ld-1)//ln)
        if bot>top: continue
        stats["b1 in linear interval"]+=top-bot+1
        for b1 in range(bot,top+1):
            t=F(u,b1)
            gd=A[-1]*t+B[-1]
            if gd*gd>1+t: continue
            stats["terminal chord passes"]+=1
            g=[a*t+b for a,b in zip(A,B)]
            S=sum(g)
            cd=(G[0]*S-k)/gd  # last row of (7)
            if cd.denominator!=1 or not 1<=cd<=k: continue
            stats["integral cd"]+=1
            cd=int(cd)
            if cd==k and gd>1: continue  # a_d=0<b_(d-1)
            post_terminal.append((d,p,r,k,b1,cd))
            # Q-first => the cosine row of theta2 is a quadratic in
            # that of theta1. Its values at shells 0,1,2 determine it
            # uniquely. Use the theta2 terminal equation, then jointly
            # solve the theta1 and theta2 equations at each shell.
            Srow=[F(0)]
            for v in g: Srow.append(Srow[-1]+v)
            th=k-G[0]
            th2=th-G[1]
            U=[1-F(G[0],k)*v for v in Srow]
            v1=F(th2,k)
            v2=((th2-k+1+b1)*v1-1)/b1
            C=(v2-1-(v1-1)*Srow[2])/(Srow[2]*(Srow[2]-1))
            V=[1+(v1-1)*x+C*x*(x-1) for x in Srow]
            if (th2-k+cd)*V[-1]!=cd*V[-2]: continue
            stats["second terminal equation"]+=1
            bb=[k]
            cc=[0]
            for i in range(1,d):
                a,b=U[i-1]-U[i],U[i+1]-U[i]
                e,f=V[i-1]-V[i],V[i+1]-V[i]
                det=a*f-e*b
                assert det!=0
                x,y=(th-k)*U[i],(th2-k)*V[i]
                cval,bval=(x*f-y*b)/det,(a*y-e*x)/det
                if any(v.denominator!=1 or v<=0 for v in (cval,bval)): break
                if cval+bval>k or cval<cc[-1] or bval>bb[-1]: break
                cc.append(int(cval))
                bb.append(int(bval))
            else:
                hits.append((d,p,r,bb,cc[1:]+[cd]))

# d<=10 was excluded for every real beta>2 by turn 11. For d>=11,
# r^5 W5 <=2K and W5>11 bound r and p. For fixed r,p the width test
# is monotone in L and proves termination without a diameter cutoff.
r=1
while 11*r**5<=2*K:
    p=2*r+1
    while r**5*W(F(p,r),5)<=2*K:
        if gcd(p,r)==1:
            beta=F(p,r)
            d=11
            while True:
                L=(d-1)//2
                wm=W(beta,L)
                unit=r**L
                if unit*wm>2*K: break
                A=[F(0),F(1)]
                B=[F(1),F(0)]
                for _ in range(2,d):
                    for v in (A,B): v.append(beta*v[-1]-v[-2])
                n=d-2
                delta=lambda v:n*n*v[n]-(2*n+1)*sum(v[:n])
                lo=-delta(B)/delta(A)
                hi=(2-B[-1])/A[-1]
                if lo<hi:
                    assert 0<lo<hi<1
                    bd=lo.numerator,lo.denominator,hi.numerator,hi.denominator,A,B
                    Lr=min(L+1,d-L-2)
                    unitR=r**Lr
                    for c in range(unit,int(2*K/wm)+1,unit):
                        for h in range(unitR,int(2*K/W(beta,Lr))+1,unitR):
                            screen(d,p,r,c,h,bd)
                d+=1
        p+=1
    r+=1
print("k<=4096, viable diameters and beta before choosing k:",
      sorted(dims),sorted(roots_seen))
print("counts:",dict(stats))
print("first integral-c_d records:",post_terminal[:8])
print("surviving formal arrays, NOT presumed realized:",hits[:12],"count",len(hits))
```
