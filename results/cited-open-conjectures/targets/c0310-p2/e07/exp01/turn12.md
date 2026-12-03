```python
from fractions import Fraction as F
from functools import cache
from math import comb

# Independent exact-rational certificate for the quartic. Start the
# infinite-height induction at 1024 rather than 8192, and retain the
# correlations between the mixed log terms for small path heights.
H = 1024
idx = [(i,k-i) for k in range(1,5) for i in range(1,k+1)]
split = {(i,j): [(a,b,i-a,j-b) for a,b in idx if a<i and b<=j] for i,j in idx}
harm = [F(0)]
for j in range(1,H+2):
    harm.append(harm[-1]+F(1,j))

def shifted_positive(c,A):
    for j in range(5):
        val = sum(comb(k,j)*c[k]*A**(k-j) for k in range(j,5))
        if val<0 or (not j and not val):
            return False
    return True

def logjet(B):
    L = {}
    for i,j in idx:
        L[i,j] = B[i,j]-sum(((a+b)*L[a,b]*B[c,d]
                              for a,b,c,d in split[i,j]),F(0))/(i+j)
    return L

C = {2:F(3),3:F(4),4:F(6)}
CLog = {2:F(7,2),3:F(5),4:F(8)}
seeds = {k:F(0) for k in C}
prev,cur = {},{(1,0):F(1)}
prefix = [F(0)]*5
slope = [None]*5
ratios = []
needed = {}
low_heights = []

for h in range(1,H+2):
    s = (h+1)//2
    B = {u:cur.get(u,F(0))/s for u in idx}
    L = logjet(B)
    ell = [F(0)]+[sum(L[i,k-i] for i in range(1,k+1)) for k in range(1,5)]
    assert ell[1]==1+harm[h//2]
    for k in C:
        assert abs(ell[k])<=CLog[k]*h**(k-1)
        if h>=H:
            seeds[k] = max(seeds[k],sum(abs(cur.get((i,k-i),0))
                                        for i in range(1,k+1))/F(h**k))
    if h<=H:
        for k in range(1,5):
            prefix[k] += ell[k]
        ratios.append([F(0),F(1)]+[ell[k]/ell[1] for k in C])
        for k in C:
            slope[k] = min(slope[k],ratios[-1][k]) if slope[k] is not None else ratios[-1][k]

        # A=S_1, and every height up to h must occur. The optional
        # downsteps use ratios ell_j,k/ell_j,1 with the SAME convex
        # weights for k=2,3,4. The tangent at S_2=-q*A^2 gives
        # 12*S_2^2 >= -24*q*A^2*S_2-12*q^2*A^4.
        def path_poly(row,q):
            b = [0,0]+[prefix[k]-row[k]*prefix[1] for k in C]
            c = 12-24*q
            return (24*b[4],24*(b[3]+row[4]),c*b[2]+24*row[3],
                    c*row[2],1-12*q*q)

        start = max(h,8)
        if shifted_positive(path_poly(slope,F(0)),prefix[1]+start-h):
            d = start
        else:
            assert h<=40,(h,"unexpected failure of the simple path bound")
            qs = [F(j,48) for j in range(13)]
            tests = [[path_poly(row,q) for row in ratios] for q in qs]
            def passed(d):
                A0 = prefix[1]+d-h
                return any(all(shifted_positive(c,A0) for c in ps) for ps in tests)
            assert passed(62)
            lo,hi = start-1,62
            while hi-lo>1:
                mid=(lo+hi)//2
                if passed(mid): hi=mid
                else: lo=mid
            d=hi
            if d>start: needed[h]=d
        if h<=16:
            low_heights.append((h,d))
    nxt = {}
    for i,j in idx:
        nxt[i,j] = (prev.get((i,j),0)+int((i,j)==(1,0))+i*L[i,j]
                    +(i-1)*L.get((i-1,j),0)-i*L.get((i,j-1),0))
    prev,cur = cur,nxt

print("exact rational recurrence through height",H+1,
      "first 16 height/degree cutoffs",low_heights,
      "all exceptional cutoffs",needed,flush=True)

# The l1 norm of the degree-k homogeneous part of A_h is X_h,k.
# Since s_h>=h/2, the linear part grows by at most
# X_{h-1,k}+(2k/h)X_{h,k}. The inequality
# (h+1)^k >= (h-1)^k+2k*h^(k-1) bounds its normalized running maximum.
# Sum the nonlinear forcing on the doubling shells starting at H.
u=9
assert 1+harm[H]<u
@cache
def S(a,b):
    x=F(1,2**a)
    m=[1/(1-x)]
    for k in range(1,b+1):
        m.append(x/(1-x)*sum(comb(k,j)*m[j] for j in range(k)))
    return sum(comb(b,j)*u**(b-j)*m[j] for j in range(b+1))/H**a

c2,c3=C[2],C[3]
force={2:S(1,2)+2*S(1,1),
       3:c2*(3*S(1,1)+4*S(1,0))+S(2,3)+2*S(2,2),
       4:4*c3*S(1,1)+(2*c2*c2+6*c3)*S(1,0)
         +c2*(4*S(2,2)+6*S(2,1))+S(3,4)+2*S(3,3)}
nonlin={2:S(1,2)/2,3:c2*S(1,1)+S(2,3)/3,
        4:c3*S(1,1)+c2*c2*S(1,0)/2+c2*S(2,2)+S(3,4)/4}
for k in C:
    cap=2*(seeds[k]+force[k])
    print("order",k,"ceil(1000*B majorant), exact log majorant",
          -((-1000*cap)//1),C[k]+nonlin[k],flush=True)
    assert cap<=C[k] and C[k]+nonlin[k]<=CLog[k]

# At h>=H, a=1+H_floor(h/2) >=15/2. For a path family, put A_*=sum
# of the mandatory first logjets; then A_*>=h(a-1). The optional
# downsteps contribute at most (A-A_*)*h^(k-1)/a to sum j^(k-1),
# since j/a_j is nondecreasing. Keep the smaller contribution of
# mandatory heights: sum_{j<=h}(j/h)^(k-1)<=h/k+1. Consequently
# |S_k| <= CLog[k]*h^(k-1)/a * (A-h*b_k), with b_k as below.
# max_A (A-b)/A^k = (k-1)^(k-1)/(k^k*b^(k-1)).
a=F(15,2)
assert 1+harm[H//2]>=a
margin=F(1)
for k in C:
    b=a*(1-F(1,k)-F(1,H))-1
    assert b>0
    margin-= (12 if k==2 else 24)*CLog[k]*(k-1)**(k-1)/(k**k*a*b**(k-1))
assert margin>0
print("all h>=1024: exact lower bound on 24*c4/(w0*A^4)",margin,flush=True)

@cache
def f(n):
    v=[1,0,0,0,0]
    for h in range(1,n+1):
        v=[(n+1-h)*v[k]+(h*v[k-1] if k else 0) for k in range(5)]
    return v

@cache
def det(J):
    if not J: return (1,0,0,0,0)
    i=len(J)-1
    v=[0]*5
    for b,j in enumerate(J):
        x,y=f(i+j),det(J[:b]+J[b+1:])
        for k in range(5):
            v[k]+=(-1)**(i+b)*sum(x[l]*y[k-l] for l in range(k+1))
    return tuple(v)

def lists(prefix,start,r,budget):
    if r==0:
        yield prefix
    else:
        for j in range(start,(budget-comb(r,2))//r+1):
            yield from lists(prefix+(j,),j+1,r-1,budget-j)

cut=max(needed.values(),default=8)
count=0
for r in range(1,cut+1):
    if r*(r-1)>=cut: break
    least=None
    n=0
    for J in lists((),0,r,cut-1-comb(r,2)):
        D=sum(J)+comb(r,2)
        if D<8: continue
        v=det(J)[4]
        if v<=0:
            print("FULL QUARTIC",v,"I",tuple(range(r)),"J",J,"D",D,flush=True)
        assert v>0
        least=min(least or (v,J),(v,J))
        n+=1
    count+=n
    print("finite rank,count,minimum(c4,J)",r,n,least,flush=True)
print("remaining range 8<=D<",cut,"full minors checked",count)
```
