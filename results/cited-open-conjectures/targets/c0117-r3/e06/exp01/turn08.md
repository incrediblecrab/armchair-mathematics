```python
from fractions import Fraction as Q
from math import comb

# Sharpen the branching bounds where k is comparable to the deficit.
# Let a=s-k, b=a+1, k>=128, b<=k. Use the tilted parent and ordinary
# up-step of turn 4. We prove bounds about two simple reference values:
#   U0=(k/(k+1))^2,  Psi=2k+a-1-2a/(k+1).
# These will give all three adjacent signs for k>=a+2 at EVERY deficit.

K = 128
# Good parent: width and height <= t=min(a,floor(k/3)).
# If t<a, the ordinary Plancherel bad probability is at most
# 2*binom(a,t+1)/(t+1)! <= 2*(8*a/(t+1)^2)^(t+1)
# <= 2*(9/16)^(t+1). This is the subsequence union bound and e^2<8.
# On good parents R^2>=2^(-4*a/(k+1-t))>=2^-8, since
# 1-x >= 2^(-2x) for 0<=x<=1/2. The tilted bad probability is thus
# at most 1024*(9/16)^(t+1) <= 1/k^2. Check the latter at the first
# t and bound the ratio between successive t by its value there.
t0 = K//3
tail_base = 1024*(3*t0+2)**2*Q(9,16)**(t0+1)
tail_ratio = Q(9,16)*Q(3*t0+5,3*t0+2)**2
assert tail_base < 1 and tail_ratio < 1

# Conditional on each good parent, the added content c satisfies
# E c=0, E c^2=a, |c|<=t. For h=1-1/(k+1-c), hbar=k/(k+1),
#   E(h-hbar) = -E[c^2/((k+1)^2*(k+1-c))],
#   E(h-hbar)^2 <= a/((k+1)^2*(k+1-t)^2).
# Consequently |b*(U-U0)| <= 3/k + b*P(bad) <= 4/k.
#
# For the child mu write V=sum_{boxes} 1/(k-content)^2. In a row,
# contents are bounded above by 0,1,...,length-1, and length<=t+1.
# Its average summand is <= the average of 1/((k-j-1)*(k-j)),
# j=0,...,t. Using columns for the lower bound telescopes likewise:
#    b/(k*(k+t+1)) <= V <= b/(k*(k-t-1)).
# Thus 1-V <= H=prod(1-1/(k-content)^2) <= 1-V+V^2/2.
# In L=E[h*(2k+b-b/k) + k*h*(H-1+b/k^2)], the first summand's
# good-parent error from Psi=hbar*(2k+b-b/k) lies in [-9/(2k),0].
# The second summand is bounded by the V interval. Bad parents cost
# at most (2k+b)*P(bad)<=3/k in either direction.
z = Q(1,3)+Q(1,K)  # (t+1)/k <= z
elo = z/(1-z)+Q(9,2*K)+Q(3,K)
ehi = z/(1+z)+1/(2*K*(1-z)**2)+Q(3,K)
eu = Q(4,K)
assert elo<Q(3,5) and ehi<Q(3,10)
print("Uniform exact errors: Psi-L <=",elo,"; L-Psi <=",ehi,
      "; b*abs(U-U0) <=",eu)

# Size increases Psi by 1-2/(k+1); increasing the column at fixed
# size increases it by >=1. For TP2 the normalized comparison is
# b*U(k+1,a-1)-(b-1)*U(k,a); reference gap >=U0, error <=3*eu.
margins = (1-Q(2,K+1)-elo-ehi, 1-elo-ehi, Q(K,K+1)**2-3*eu)
assert min(margins)>0
print("Lower margins (size L, column L, normalized TP2):",*margins)

# Check the analytic envelopes against exact stable RSK coefficients.
# Only use B_s[j] where s>=2j, including for the shifted numerator.
H = 224
last = 320+H+1
G = [[1]*(H+2),[1,0]+[1]*H]
for s in range(1,last):
    p,q = G[-2:]
    G.append([q[j]+((2*s-1)*q[j-1] if j else 0)
              +(q[j-2]-s*s*p[j-2] if j>=2 else 0) for j in range(H+2)])
checks = 0
for k in range(K,321):
    for a in range(min(H,k-2)+1):
        s,b = k+a,a+1
        g = G[s][a]
        x = G[s+1][b]
        ldiff = (x-G[s][b])*(k+1)-g*((2*k+a-1)*(k+1)-2*a)
        lden = g*(k+1)
        assert -3*lden <= 5*ldiff and 10*ldiff <= 3*lden
        udiff = b*x*(k+1)**2-k*k*(s+1)**2*g
        uden = (s+1)**2*g*(k+1)**2
        assert k*b*abs(udiff) <= 4*uden
        checks += 1
print("Exact RSK envelope checks:",checks)

# Full-D consequence: for a paired split i<j<=v, i=d-j>=w+1-r.
# All adjacent tests used have starting deficit <=r-2 (turn 7).
# For an unpaired split, only size steps at column j>=w+1-r are
# needed, since L(v,i)<=2v-1<2j-1=L(j,j). The diagonal obeys
# the same bounds. Thus w=n>=2r-1 gives k>=r>=a+2 everywhere.
# If a<=128 use the prior finite/Newton certificates; otherwise
# k>=128 and the uniform margins above apply. No restriction on m.
#
# Verify both the signed pairing and full convolution on cases beyond
# r=130, using unrestricted Gessel rows for the smaller factor.
from math import factorial
M = 150
T = 2*M-1
fac = [factorial(n) for n in range(T+1)]
sq,df = [],[]
for n in range(T+1):
    b = [comb(n,i) for i in range(n+1)]
    sq.append([x*x for x in b])
    df.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(n//2+1)])
A = [[0]*(M+2) for _ in range(M+1)]
prev,cur = [1]+[0]*T,[1]*(T+1)
for s in range(1,M+1):
    A[s][1]=1
for k in range(1,M):
    hi=T-k
    nxt=fac[:k+2]+[0]*(hi-k-1)
    for n in range(k+2,hi+1):
        nxt[n]=(sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(df[n]))
                -sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1)))
    for n in range(k+1,M+1):
        A[n][k+1]=nxt[n]-cur[n]
    prev,cur=cur,nxt
assert all(sum(A[n])==fac[n] for n in range(1,M+1))

def large(n,k):
    if not 1<=k<=n:
        return 0
    a=n-k
    assert a<=H and 2*a<=n
    return G[n][a]

full = paired = unpaired = diagonal = 0
for r in (131,137,149,175,200,224):
    w = 2*r
    for m in range(2,M+1):
        v,d = m-1,m+w-r
        D = sum(A[v][i]*large(w+1,d-i)-A[m][i]*large(w,d-i)
                for i in range(max(1,d-w-1),min(m,d-1)+1)
                if i<=v)
        j = d-m
        if 1<=j<=w:
            D -= A[m][m]*large(w,j)
        def term(i,j):
            # Avoid requesting a row entry outside this coefficient's support.
            return (A[v][i]*(large(w+1,j)-large(w,j-1))
                    -(A[m][i]-A[v][i-1])*large(w,j))
        total=0
        for i in range(max(1,d-w),min(v,d-1)+1):
            j=d-i
            if j<i:
                continue
            t=term(i,j)
            if i<j<=v:
                t+=term(j,i)
                paired+=1
            elif j>v:
                unpaired+=1
            else:
                diagonal+=1
            assert t>=0
            total+=t
        assert D==total and D>0
        full+=1
print("Positive full D at n=2r, beyond r=130:",full,
      "; nonnegative paired, unpaired, diagonal contributions:",paired,unpaired,diagonal)
```
