```python
from fractions import Fraction as F
from collections import Counter

# d=14 is even: every vertex is the center of an induced 3-claw.
# Choose one inward neighbor toward each vertex of a fiber at distance 7.
# Test whether any winning array can fail the following three inequalities:
#   a+1 > 5(c-1),   k < 4(a+1)-6(c-1),   a+2-2(c-1) >= 5,
# where a=a1, c=c2. The first two are the s=3 clique-geometry conditions
# (Metsch). The third ensures the resulting lines have size at least 5.
# Also test 2(a+1)<k so the local clique argument can be proved directly.
#
# Exactly three lines per vertex would be necessary: at most three by
# clique geometry, at least three by the claw. Then A+3I=NN^T, where
# N has at most 3v/5 columns. Multiplicity of -3 is at least 2v/5.
# But strict interlacing in the even fold puts the entire least eigenspace
# in the fiber-constant space, of dimension v/3.

def ceilq(a,b):
    return -((-a)//b)

def excluded_ratio(xhi,yhi,xlo,B,C,m,even):
    # B is an upper bound on b1/k, C a lower bound on c2/k.
    # R_h=u_h/u_{h-1}. For 2<=h<m:
    # R_{h+1} <= 1-[(1-x)+C(1/R_h-1)]/B.
    # All R_h for h<m must be positive; R_m=0 in an even fold
    # and R_m>0 in an odd fold.
    if yhi<=C or B<=0 or yhi<=0:
        return True
    R=min(F(1),yhi/xlo)
    for h in range(2,m):
        R=1-((1-xhi)+C*(1/R-1))/B
        if R<0 or (R==0 and (h+1<m or not even)):
            return True
    return False

def finite(k,a,c,d):
    I,J=(d-2)**2,(d-1)**2
    Y=F(3*I-2*d*d,d*d)
    b=k-a-1
    B,C=F(b,k),F(c,k)
    if C>=Y:
        return None
    def y(x):
        return (k*x*x-a*x-1)/b
    stack=[(F(2*(J-I),I),F(1),0)]
    while stack:
        l,h,dep=stack.pop()
        # On the part where y(x)>0 the quadratic is strictly increasing.
        yl=max(F(0),y(l))
        yh=min(Y,y(h),(I*h-2*(J-I))/J)
        if yh<=yl or excluded_ratio(h,yh,l,B,C,d//2,d%2==0):
            continue
        if dep>=24:
            return l,h
        mid=(l+h)/2
        stack.extend([(mid,h,dep+1),(l,mid,dep+1)])
    return None

print("d=13, remaining claw parameters with c2>=2:")
for k,a in ((21,6),(24,7),(27,8)):
    print(k,a,finite(k,a,2,13))
print("If c2=1 instead: every local component is K_(a+1), so both cover and")
print("quotient have exactly 3 lines per vertex, each of size a+2>3.")
print("Both least eigenvalues equal -3, impossible for an odd fold.")

def large(K,limit=9):
    # Compactify all k>=K with 0<=z=1/k<=1/K.
    # A=(a+1)/k=1-B, B=(1-x)(x+z)/(x-y):
    # B decreases in x and increases in y,z.
    I,J=144,169
    Y=F(10,49)
    def xmin(y):
        return (2*(J-I)+J*y)/I
    tally=Counter()
    left=[]
    def visit(yl,yh,wl,wh,dep):
        # x=xmin(y)+(1-xmin(y))*w, increasing in both arguments.
        xl=xmin(yl)+(1-xmin(yl))*wl
        xh=xmin(yh)+(1-xmin(yh))*wh
        assert xl>yh
        Z=F(1,K)
        B=min(F(1),(1-xl)*(xl+Z)/(xl-yh))
        Amin=1-B
        Amax=1-(1-xh)*xh/(xh-yl)
        # A+2nd-neighbor inclusion-exclusion: A <= 1/3+C-z.
        claw=max(F(0),Amin-F(1,3))
        # If any of the three line inequalities fails, C is at least:
        bad=min(Amin/5,(4*Amin-1)/6,(Amin-Z)/2)
        if 2*Amax>=1: bad=F(0)  # additionally enforce 2(a+1)<k
        if excluded_ratio(xh,yh,xl,B,max(claw,bad),7,True):
            tally[dep]+=1
            return
        if dep==limit:
            left.append((yl,yh,wl,wh))
            return
        ym,wm=(yl+yh)/2,(wl+wh)/2
        for u,v in ((yl,ym),(ym,yh)):
            for s,t in ((wl,wm),(wm,wh)):
                visit(u,v,s,t,dep+1)
    visit(F(0),Y,F(0),F(1),0)
    return dict(sorted(tally.items())),left

K=128
tally,left=large(K)
print("d=14, all k>=128: certified boxes by depth:",tally,
      "unresolved boxes:",len(left),"first:",left[:2],flush=True)

remaining=[]
checked=0
for k in range(2,K):
    for a in range(k-1):
        need=min(1+ceilq(a+1,5),1+ceilq(4*(a+1)-k,6),ceilq(a,2))
        if 2*(a+1)>=k:
            need=1
        c=max(1,need,ceilq(3*a+6-k,3))
        if 49*c>=10*k:
            continue
        checked+=1
        bracket=finite(k,a,c,14)
        if bracket is not None:
            # Now enforce integer k2=k*b1/c2 and actually enumerate c2.
            for cc in range(c,(10*k-1)//49+1):
                if k*(k-a-1)%cc:
                    continue
                ans=finite(k,a,cc,14)
                if ans is not None:
                    remaining.append((k,a,cc,ans))
print("d=14, k<128: tested (k,a1) after initial bound:",checked)
print("Remaining (k,a1,c2) by k:",sorted(Counter(k for k,a,c,v in remaining).items()))
print("First remaining tuples:",remaining[:24])
```
