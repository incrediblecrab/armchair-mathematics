```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb

# Use the same x,v coordinate that groups the jumps, but take ratios of
# contiguous Hankel determinants before estimating derivatives. This gives
# a two-step recurrence for all heights, rather than a separate flow for
# each rank. Test it independently against the actual defining products.
#
# For the exponentially tilted moments m_n(z)=G^(n+1)(z), the Stieltjes
# coefficients satisfy (log alpha_h)'=alpha_{h+1}-alpha_{h-1}, alpha_0=0.
# Write alpha_h=exp(x) A_h(v,t). Then A_0=0, A_1=1+v, and
# A_{h+1}=A_{h-1}+1+v+v(1+v-t)*partial_v log A_h.
# Keep v,t independent until the end: at z=0 evaluate v=t.
P = 1 << 104
H = 8192
zero = (0,0)
one = (P,P)
inds = [(i,k-i) for k in range(1,5) for i in range(1,k+1)]

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def neg(x):
    return -x[1],-x[0]

def scale(x,n):
    assert n >= 0
    return n*x[0],n*x[1]

def div(x,n):
    return x[0]//n,-((-x[1])//n)

def mul(x,y):
    v = [a*b for a in x for b in y]
    return min(v)//P,-((-max(v))//P)

def magnitude(x):
    return max(-x[0],x[1])

def total(v):
    return sum(x[0] for x in v),sum(x[1] for x in v)

splits = {(i,j):[(a,b,i-a,j-b) for a,b in inds if a<i and b<=j]
          for i,j in inds}

def logjet(B):
    L = {}
    for i,j in inds:
        mix = total([scale(mul(L[a,b],B[c,d]),a+b)
                     for a,b,c,d in splits[i,j]])
        L[i,j] = add(B[i,j],neg(div(mix,i+j)))
    return L

@cache
def f(n):
    v = [1,0,0,0,0]
    for h in range(1,n+1):
        a = n+1-h
        v = [a*v[k]+(h*v[k-1] if k else 0) for k in range(5)]
    return tuple(v)

def shifted_positive(c,A):
    return all(sum(comb(i,j)*c[i]*A**(i-j) for i in range(j,5))
               > (0 if j==0 else -F(1,10**40))
               for j in []) if False else (
        sum(c[i]*A**i for i in range(5))>0 and
        all(sum(comb(i,j)*c[i]*A**(i-j) for i in range(j,5))>=0
            for j in range(1,5)))

prev = {}
cur = {(1,0):one}
logsums = [zero]*5
slopes = [None]*5
seeds = [F(0)]*5
small = []
fail = {}
logcap = [None,None,F(7,2),F(5),F(8)]
minseed = None

for h in range(1,H+2):
    s = (h+1)//2
    B = {u:div(cur.get(u,zero),s) for u in inds}
    L = logjet(B)
    ell = [zero]+[total([L[i,k-i] for i in range(1,k+1)]) for k in range(1,5)]
    assert ell[1][0]>0
    if h<=32:
        small.append([scale(one,s)]+[scale(total([B[i,k-i] for i in range(1,k+1)]),s)
                                     for k in range(1,5)])
    for k in (2,3,4):
        assert F(magnitude(ell[k]),P)<=logcap[k]*h**(k-1),(h,k,ell[k])
    if h>=H:
        minseed = F(ell[1][0],P) if minseed is None else min(minseed,F(ell[1][0],P))
        for k in (2,3,4):
            bound = sum(magnitude(cur.get((i,k-i),zero)) for i in range(1,k+1))
            seeds[k] = max(seeds[k],F(bound,P*h**k))

    # A path family of maximum height h has at least one downstep of
    # every height 1,...,h. Additional downsteps have first logjet >=1.
    # Bound S_k=sum ell_k from below by slope_k*A+intercept_k, A=S_1.
    if h<=H:
        for k in range(1,5):
            logsums[k] = add(logsums[k],ell[k])
        for k in (2,3,4):
            lo = ell[k][0]
            slope = F(lo,ell[1][1] if lo>=0 else ell[1][0])
            slopes[k] = slope if slopes[k] is None else min(slopes[k],slope)
        b = [0,0]+[F(logsums[k][0],P)
                   -slopes[k]*F(logsums[1][int(slopes[k]>0)],P) for k in (2,3,4)]
        c = [24*b[4],24*(b[3]+slopes[4]),12*b[2]+24*slopes[3],12*slopes[2],F(1)]
        d = max(8,h)
        while not shifted_positive(c,F(logsums[1][0],P)+d-h):
            d += 1
            if d>max(256,h+256):
                raise ArithmeticError(("height margin did not close",h,d))
        if d>max(8,h):
            fail[h]=d
    nxt = {}
    for i,j in inds:
        x = add(prev.get((i,j),zero),scale(L[i,j],i))
        if (i,j)==(1,0): x=add(x,one)
        if i>1: x=add(x,scale(L[i-1,j],i-1))
        if j: x=add(x,neg(scale(L[i,j-1],i)))
        nxt[i,j]=x
    prev,cur = cur,nxt

# Rebuild the first 32 moments as ordinary Dyck path partition functions.
def pmul(v,w):
    return tuple(total([mul(v[i],w[k-i]) for i in range(k+1)]) for k in range(5))

tab = {0:(one,zero,zero,zero,zero)}
for step in range(1,65):
    new = {}
    for h,v in tab.items():
        dest = []
        if h+1<=64-step: dest.append((h+1,v))
        if h: dest.append((h-1,pmul(v,small[h-1])))
        for j,w in dest:
            old = new.get(j,(zero,)*5)
            new[j] = tuple(add(a,b) for a,b in zip(old,w))
    tab = new
    if step%2==0:
        assert all(a<=P*c<=b for (a,b),c in zip(tab[0],f(step//2)))
print("Dyck reconstruction encloses defining-product jets through n=32",flush=True)
print("finite-height exceptions h: least sufficient D",fail,flush=True)

# Infinite-height certificate. Put X_{h,k}=sum_{i+j=k}|[v^i t^j]A_h|.
# With B_h=A_h/s_h and log B_h=B_h-1+nonlinear terms, the recurrence
# gives X_{h+1,k} <= X_{h-1,k}+(2k/h)X_{h,k}+force_{h,k}.
# (h+1)^k >= (h-1)^k+2k*h^(k-1), so the running maximum of X/h^k
# increases by at most force/(h+1)^k. Bound the total tail by dyadic sums.
C2,C3,C4 = 3,4,6
u = 12
# [v]B_h=1+H_floor(h/2) by the two-step recurrence; over a doubling
# shell its increment is <=1. Thus on shell [H*2^s,2H*2^s) it is <=u+s.
assert 1+sum(F(1,j) for j in range(1,H+1))<u
assert minseed>=9
@cache
def S(a,b):
    # sum_{s>=0} (u+s)^b/(H*2^s)^a.
    x=F(1,2**a)
    m=[1/(1-x)]
    for k in range(1,b+1):
        m.append(x/(1-x)*sum(comb(k,j)*m[j] for j in range(k)))
    return sum(comb(b,j)*u**(b-j)*m[j] for j in range(b+1))/H**a

forces = {
    2:S(1,2)+2*S(1,1),
    3:C2*(3*S(1,1)+4*S(1,0))+S(2,3)+2*S(2,2),
    4:4*C3*S(1,1)+(2*C2**2+6*C3)*S(1,0)
      +C2*(4*S(2,2)+6*S(2,1))+S(3,4)+2*S(3,3)}
nonlinear = {2:S(1,2)/2,3:C2*S(1,1)+S(2,3)/3,
             4:C3*S(1,1)+F(C2**2,2)*S(1,0)+C2*S(2,2)+S(3,4)/4}
for k,C in ((2,C2),(3,C3),(4,C4)):
    major = 2*(seeds[k]+forces[k])
    print("order",k,"ceil(1000*tail B majorant)",-((-1000*major)//1),
          "B cap",C,"log cap",logcap[k],flush=True)
    assert major<=C and C+nonlinear[k]<=logcap[k]
# Thus |ell_{j,k}| <= logcap[k]*j^(k-1) at EVERY height.
# j/a_j is nondecreasing, a_j=1+H_floor(j/2). Mandatory heights give
# A>=sum_{j<=h} a_j >= h*(a_h-1). This bounds |S_k|/A by
# logcap[k]*h^(k-1)/a_h, even with arbitrarily many additional steps.
margin = 1-12*logcap[2]/(9*8)-24*logcap[3]/(9*8**2)-24*logcap[4]/(9*8**3)
assert margin>0
print("all h >=8192: 24*[t^4](normalized path weight)/A^4 >=",margin,flush=True)

# Only the small-degree region not certified by the height bounds needs
# direct determinants. D=B+sum J; generate strictly increasing J directly.
Dcut = max(fail.values(),default=8)
def lists(r,D):
    def rec(prefix,start,left,budget):
        if not left:
            yield prefix
            return
        end=(budget-comb(left,2))//left
        for j in range(start,end+1):
            yield from rec(prefix+(j,),j+1,left-1,budget-j)
    yield from rec((),0,r,D- comb(r,2))

@cache
def det(J):
    if not J: return (1,0,0,0,0)
    i=len(J)-1
    out=[0]*5
    for b,j in enumerate(J):
        v,w=f(i+j),det(J[:b]+J[b+1:])
        s=(-1)**(i+b)
        for k in range(5):
            out[k]+=s*sum(v[l]*w[k-l] for l in range(k+1))
    return tuple(out)

print("directly checking 8 <= D <",Dcut,flush=True)
for r in range(1,Dcut+1):
    if r*(r-1)>=Dcut: break
    count=bad=0
    least=None
    for J in lists(r,Dcut-1):
        D=comb(r,2)+sum(J)
        if D<8: continue
        i=r-1
        val=0
        for b,j in enumerate(J):
            v,w=f(i+j),det(J[:b]+J[b+1:])
            val+=(-1)**(i+b)*sum(v[l]*w[4-l] for l in range(5))
        count+=1
        if val<=0:
            bad+=1
            print("FULL QUARTIC",val,"I",tuple(range(r)),"J",J,"D",D,flush=True)
        if least is None or val<least[0]: least=(val,J)
    print("rank,count,nonpositive,least(c4,J)",r,count,bad,least,flush=True)
```
