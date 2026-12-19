```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod

H = [Q(0)]
for n in range(1, 520):
    H.append(H[-1] + Q(1,n))

# p is the spacing of the extra exponent. Jets below are in e=p-1.
# W_L(p) is obtained from e^x(1+v*e^(p*x)) d/dx by extracting [v^L].
# The cubic also contains E, from a single double jump of weight t^3.
def mul(a,b):
    return (a[0]*b[0], a[0]*b[1]+a[1]*b[0],
            a[0]*b[2]+a[1]*b[1]+a[2]*b[0])

@cache
def w(n,s):
    if s<0 or s>=n: return (0,0,0)
    if n==1: return (1,0,0)
    a=mul((n-1+s,s,0),w(n-1,s))
    b=mul((n-2+s,s-1,0),w(n-1,s-1))
    return tuple(x+y for x,y in zip(a,b))

@cache
def alloc(r,L):
    return tuple(tuple(u.count(i) for i in range(r))
                 for u in combinations_with_replacement(range(r),L))

def layers(N):
    r=len(N)
    pairs=list(combinations(range(r),2))
    W=[]
    for L in range(4):
        grouped={}
        for s in alloc(r,L):
            v=(1,0,0)
            for n,d in zip(N,s): v=mul(v,w(n,d))
            for i,j in pairs:
                b=s[j]-s[i]
                v=mul(v,(N[j]-N[i]+b,b,0))
            K=tuple(sorted(n+d for n,d in zip(N,s)))
            grouped[K]=tuple(a+b for a,b in zip(grouped.get(K,(0,0,0)),v))
        if L==3: assert all(v[0]>=0 for v in grouped.values())
        W.append(tuple(sum(v[h] for v in grouped.values()) for h in range(3)))
    E=0
    for i,n in enumerate(N):
        K=list(N)
        K[i]+=2
        E+=comb(n,2)*prod(w(a,0)[0] for a in N)*prod(K[j]-K[k] for k,j in pairs)
    return W,E

@cache
def f(n):
    v=[1,0,0,0]
    for h in range(1,n+1):
        v=[(n+1-h)*x+(h*v[k-1] if k else 0) for k,x in enumerate(v)]
    return v

def original(N):
    @cache
    def minor(mask):
        if not mask: return (1,0,0,0)
        i=mask.bit_count()-1
        v=[0]*4
        for j,n in enumerate(N):
            if mask>>j&1:
                a,b=f(i+n-1),minor(mask^(1<<j))
                sg=(-1)**((mask>>(j+1)).bit_count())
                for k in range(4):
                    v[k]+=sg*sum(a[h]*b[k-h] for h in range(k+1))
        return v
    return minor((1<<len(N))-1)[3]

def constants(r,M):
    B=comb(r,2)
    u,h=H[M]-1,H[r-1]
    # In a crossed +2 group, w(n,2) <= w(n,1)*w(n+1,1)/2
    # after normalizing each column by (n-1)!.
    # At a triple collision the +2 Vandermonde slope equals -2 times
    # the paired (+1,+1) slope, so the grouped derivative is nonpositive.
    d1=u+h
    d11=2+u*h+r*h*(u+h)
    d2=4*u+6*h
    ins2=max(Q(0),(M+1)*(H[M+1]-H[3])/2)
    ins3=max(Q(0),(M+2)*(H[M+2]-H[5])/3)
    a=ins3+B-1-d2
    b=comb(B,2)-1-B*d1-d11
    return d1,d11,d2,ins2,ins3,a,b

cases={N for r in range(2,6) for N in combinations(range(1,12),r)}
for r in (2,3,4,6,8):
    for start in (1,12,56):
        for gap in (1,2,7):
            cases.add(tuple(start+i*gap for i in range(r)))
    cases.add(tuple(range(1,r))+(130,))

for N in sorted(cases):
    r,M=len(N),N[-1]
    B=comb(r,2)
    W,E=layers(N)
    d1,d11,d2,ins2,ins3,a,b=constants(r,M)
    z0,z1,z2,z3=(v[0] for v in W)
    assert W[1][1]<=d1*z1
    assert W[1][2]>=-d11*z1
    assert W[2][1]<=d2*z2
    assert E>=-z2
    assert z2>=ins2*z1 and z3>=ins3*z2
    c=(comb(B,3)*z0+(comb(B,2)-1)*z1-B*W[1][1]+W[1][2]
       +B*z2-W[2][1]+E+z3)
    assert c==original(N)
    assert c>=comb(B,3)*z0+a*z2+b*z1
    if c<0:
        print("NEGATIVE VERIFIED: I,J,c =",tuple(range(r)),tuple(n-1 for n in N),c)
        break
else:
    print("Exact product, cubic spacing-derivative decomposition, and all six bounds agree:",len(cases))

# A shape-independent certificate for each (r,M): if a>=0 and a*ins2+b>=0,
# the size-three path mass and the row factor pay every signed correction.
exceptions={}
for r in range(2,129):
    for M in range(r,257):
        *_,ins2,ins3,a,b=constants(r,M)
        if a<0 or a*ins2+b<0:
            exceptions.setdefault(r,[]).append(M)
print("Sufficient bound fails in r<=128, M<=256 only at:")
for r,ms in exceptions.items():
    print("r, first/last M, number of M, number of column sets:",
          r,min(ms),max(ms),len(ms),sum(comb(m-1,r-1) for m in ms))
print("total remaining column sets on grid:",
      sum(comb(m-1,r-1) for r,ms in exceptions.items() for m in ms))

# For M>=256: u=H_M-1>5, h=H_(r-1)<=u+1<=6u/5, and r<=M.
# ins2 >= (M+1)(u-5/6)/2 >= 5Mu/12;
# ins3 >= (M+2)(u-77/60)/3 >= Mu/5.
# Split a= B + (ins3-1-4u-6h); use B*ins2 to pay B*(u+h).
# The residual multiple of W1 pays 3+u*h+r*h*(u+h).
M=256
u=Q(5)
h_over_u=Q(6,5)
assert H[M]-1>u
left=(Q(1,5)-(1/u+4+6*h_over_u)/M)*Q(5,12)
right=3/(M*M*u*u)+h_over_u/(M*M)+h_over_u*(1+h_over_u)/M
print("M>=256 uniform normalized margin bound:",left-right,
      "; B multiplier margin:",Q(5,12)*M-(1+h_over_u))
assert left>right and Q(5,12)*M>1+h_over_u
```
