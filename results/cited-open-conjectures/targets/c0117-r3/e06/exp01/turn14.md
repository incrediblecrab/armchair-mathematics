```python
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial

# Bootstrap the certified first 20 columns and a finite rectangle into
# a wider infinite strip in m, without assuming any unproved rate sign.
W, K0 = 400, 20
M = W + 1
K = (M + 1)//2
T = M + K - 1
fac = [factorial(n) for n in range(T+1)]

# Stable first-row deficits provide the upper half of each row. Also
# use their cumulative tails to initialize Gessel's recurrence exactly.
H = K+2
G = [[1]*(H+1), [1,0]+[1]*(H-1)]
for s in range(1,2*K+3):
    p,q = G[-2:]
    G.append([q[a] + ((2*s-1)*q[a-1] if a else 0)
              + (q[a-2]-s*s*p[a-2] if a>=2 else 0)
              for a in range(H+1)])
tails = [list(accumulate(row[:s//2+1])) for s,row in enumerate(G)]
sq,df = [],[]
for n in range(T+1):
    b = [comb(n,i) for i in range(n+1)]
    sq.append([z*z for z in b])
    df.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(n//2+1)])

A = [[0]*(M+2) for _ in range(M+1)]
A[0][0] = 1
prev,cur = [1]+[0]*T,[1]*(T+1)
for n in range(1,M+1):
    A[n][1] = 1
for k in range(1,K):
    hi = T-k
    stop = min(hi,2*(k+2))
    nxt = fac[:k+2]+[fac[n]-tails[n][n-k-2] for n in range(k+2,stop+1)]
    for n in range(stop+1,hi+1):
        nxt.append(sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(df[n]))
                   -sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1)))
    for n in range(k+1,M+1):
        A[n][k+1] = nxt[n]-cur[n]
    prev,cur = cur,nxt
for n in range(1,M+1):
    for k in range((n+1)//2,n+1):
        if k<=K:
            assert A[n][k]==G[n][n-k]
        else:
            A[n][k]=G[n][n-k]
    assert sum(A[n])==fac[n] and min(A[n][1:n+1])>0
assert A[17][9]==4142847526101

B = [[0]*(M+2) for _ in range(W+1)]
for s in range(1,W+1):
    for k in range(1,s+1):
        B[s][k]=A[s+1][k]-A[s][k-1]
    assert B[s][s]==2*s-1

def diag(s,k,j):
    v,w,d=s,s+1,k+j
    def term(i,h):
        return A[v][i]*B[w][h]-B[v][i]*A[w][h]
    pair=term(k,j)+(term(j,k) if j!=k else 0)
    full=sum(A[v][i]*A[w+1][d-i]-A[v+1][i]*A[w][d-i]
             for i in range(max(1,d-w-1),min(v+1,d-1)+1))
    return v+1,w,d,pair,full

counts=[[0,0,0] for _ in range(3)]
first=[None]*3
for s in range(1,W+1):
    for k in range(1,s+1):
        vals=(A[s][k]*A[s+1][k+1]-A[s][k+1]*A[s+1][k] if k<s else None,
              A[s][k]*B[s][k+1]-A[s][k+1]*B[s][k] if k<s else None,
              A[s][k]*B[s+1][k]-A[s+1][k]*B[s][k] if s<W else None)
        for t,z in enumerate(vals):
            if z is None:
                continue
            counts[t][0 if z>0 else 1 if z==0 else 2]+=1
            if z<0 and first[t] is None:
                first[t]=(s,k,z,diag(s,k,k+(t!=2)) if s<W else None)
assert all(A[s][s]*A[s+1][s+1]==1 for s in range(1,W+1))
print("Rows through",M,"; adjacent TP2 / column-L / size-L (+,0,-):",counts,
      "; additional TP2 support-edge minors of value 1:",W)
print("First failures:",first)
assert first==[None]*3

# Global RSK hook bound from turn 11: L(s,j) >= (s+1)j^2/(s+j^2).
# Its right side is increasing in both arguments. All columns j>K0
# therefore have L(s,j)>=F uniformly in s>=W.
F=Fraction((W+1)*(K0+1)**2,W+(K0+1)**2)
V=F//2
ratios=[Fraction(A[W][i-1],A[W][i]) for i in range(1,K0+1)]
assert max(ratios)<1 and V<W
print("Uniform large-column rate floor F =",F,"; floor(F/2) =",V,
      "; maximum low-column A(W,i-1)/A(W,i) < 1 at i =",1+ratios.index(max(ratios)))

# Proof of the bootstrap. Let v<=V and w>=W. All small-row rates are
# <=L(v,v)=2v-1 by the finite rectangle. If both split indices exceed
# K0, even the UNPAIRED ordered terms are nonnegative, since F>=2v.
# Both-low pairs are covered by the infinite strips. An unpaired j>v
# is positive by L(w,j)>=2j-1 if j<=K0, or L(w,j)>=F otherwise.
#
# For the only remaining pair i<=K0<j<=v, L(w,j)>=F>L(v,j).
# If L(w,i)>=L(v,j), both ordered terms are already nonnegative.
# Otherwise L(s,i)<=L(w,i)<L(v,j)<=2v-1 throughout W<=s<=w,
# by the proved low-column size monotonicity. Low-column TP2 implies
# A(s,i-1)/A(s,i)<=A(W,i-1)/A(W,i)<1 (ratio zero for i=1).
# Hence throughout W<=s<w,
#   R(s,i)=L(s,i)+A(s,i-1)/A(s,i)<2v<=F<=L(s,j)<=R(s,j).
# The TP2 determinant of (v,W;i,j) is nonnegative by the rectangle;
# chaining these raw growth ratios proves TP2 for (v,w;i,j). Since
# L(w,i)>=L(v,i) and L(v,j)>=L(v,i), the signed pair is nonnegative.
# This proves EVERY full coefficient for m<=V+1, with no bound on n.

# Audit this very case split at the interface, using integer arithmetic
# throughout, and independently compare to the unshifted full convolution.
mixed=[0,0]
checked=pos=zero=0
for v in range(1,V+1):
    p=[0]*(v+W+2)
    for i in range(1,v+1):
        for j in range(i,W+1):
            t=A[v][i]*B[W][j]-B[v][i]*A[W][j]
            if i<j<=v:
                rev=A[v][j]*B[W][i]-B[v][j]*A[W][i]
                if i<=K0<j:
                    hard=B[W][i]*A[v][j]<B[v][j]*A[W][i]
                    mixed[int(hard)]+=1
                    if hard:
                        assert A[v][i]*A[W][j]>=A[v][j]*A[W][i]
                        assert A[W+1][i]<2*v*A[W][i]
                    else:
                        assert min(t,rev)>=0
                t+=rev
            assert t>=0
            p[i+j]+=t
    for d in range(2,v+W+2):
        full=sum(A[v][i]*A[W+1][d-i]-A[v+1][i]*A[W][d-i]
                 for i in range(max(1,d-W-1),min(v+1,d-1)+1))
        assert p[d]==full
        assert (full==0) == (d in (2,v+W+1))
        pos+=full>0
        zero+=full==0
        checked+=1
print("Interface mixed pairs (ordered signs suffice / TP2 needed):",mixed)
print("Full coefficients at n=400, m=2..%d:"%(V+1),checked,
      "; positive / zero:",pos,zero)
print("Certified: every n<=400, and every m<=%d for unbounded n."%(V+1))
```
