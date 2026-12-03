```python
from math import comb, factorial

# Close the finite gaps below every Newton certificate from turn 2.
# This will allow a proof for FULL convolutions at every deficit r<=130,
# with no bound on either permutation size.
H = 128
N, K = 2*H+4, H+3
T = N+K-1
fac = [factorial(n) for n in range(T+1)]
sq, df = [], []
for n in range(T+1):
    b = [comb(n,i) for i in range(n+1)]
    sq.append([x*x for x in b])
    df.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(n//2+1)])

A = [[0]*(N+2) for _ in range(N+1)]
A[0][0] = 1
prev,cur = [1]+[0]*T, [1]*(T+1)
for n in range(1,N+1):
    A[n][1] = 1
for k in range(1,K):
    hi = T-k
    nxt = fac[:k+2]+[0]*(hi-k-1)
    for n in range(k+2,hi+1):
        nxt[n] = (sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(df[n]))
                  -sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1)))
    for n in range(k+1,N+1):
        A[n][k+1] = nxt[n]-cur[n]
    prev,cur = cur,nxt

# Only genuinely stable entries can occur beyond the last Gessel column.
h = H+2
G = [[1]*(h+1), [1,0]+[1]*(h-1)]
for s in range(1,N):
    p,q = G[-2:]
    G.append([q[j]+((2*s-1)*q[j-1] if j else 0)
              +(q[j-2]-s*s*p[j-2] if j>=2 else 0) for j in range(h+1)])
for n in range(1,N+1):
    for k in range(max(1,(n+1)//2),n+1):
        if k<=K:
            assert A[n][k]==G[n][n-k]
        else:
            A[n][k]=G[n][n-k]
    assert sum(A[n])==fac[n] and min(A[n][1:n+1])>0

def B(s,k):
    return A[s+1][k]-A[s][k-1]

def tests(s,k):
    return (A[s][k]*A[s+1][k+1]-A[s][k+1]*A[s+1][k],
            B(s,k+1)*A[s][k]-B(s,k)*A[s][k+1],
            B(s+1,k)*A[s][k]-B(s,k)*A[s+1][k])

for t,name in enumerate(("TP2","column rate","size rate")):
    pos = 0
    zero = []
    neg = []
    for a in range(0 if t==2 else 1,H+1):
        base = 2*a+(1,2,3)[t]
        for s in range(a+1,base):
            k = s-a
            z = tests(s,k)[t]
            if z>0:
                pos += 1
            elif z==0:
                zero.append((s,k))
            else:
                neg.append((s,k,z))
    print(name,"finite remainder (+,0,-):",(pos,len(zero),len(neg)),
          "zeros outside k=1:",[v for v in zero if v[1]!=1],
          "first negative:",neg[:1])
    assert not neg

# Uniform boundary comparison needed only for unpaired splits:
# L(s,k)<=2s-1, with equality at k=s. Here is a branching proof.
# Write F(k,nu)=f^(k,nu), zero for inadmissible shapes. Down-branch in
# F(k,mu)-F(k-1,mu), then up-branch in F(k,mu)+F(k-1,mu).
# L is the F(k,nu)^2-weighted mean over |nu|=s-k of
#   s+1 - 1_{width(nu)<k} + [s F(k-1,nu)-F(k+1,nu)]/F(k,nu).
# F(k+1,nu)>=F(k,nu) by appending the largest entry. Removing the top
# corner gives s F(k-1,nu)/F(k,nu)<=prod_{j<k}(1+1/(k-j))=k
# by hooks (also true if inadmissible). Thus L<=s+k<=2s-1 for k<s.
# At k=s the hook (s,1) and the top identity permutation give L=2s-1.
eq = []
for s in range(1,N):
    for k in range(1,s+1):
        z = (2*s-1)*A[s][k]-B(s,k)
        assert z>=0
        if not z:
            eq.append((s,k))
assert eq==[(s,s) for s in range(1,N)]
print("Uniform branching bound checked at",N*(N-1)//2,"entries; equality only at k=s.")

# Why r<=H+2: after canceling the shifted product, any split has
# (v-i)+(w-j)=r-1. For i<j<=v the swapped split is also supported.
# Every TP2 or size step needed in the pair starts at deficit <=w-1-i
# <=r-2, and each column step starts at deficit <=v-i<=r-2 (w>j).
# The same size-step bound holds on a diagonal. For unpaired j>v use
# L(v,i)<=2v-1<2j-1=L(j,j)<=L(w,j); its size steps start at
# deficit <=w-j-1<=r-2. Thus ALL required adjacent tests are certified.
# Strictness: if 3<=d<=v+1 use pair (1,d-1); if v+2<=d<=v+w take
# j=min(w,d-1)>v. There is therefore a strictly positive contribution.

r = H+2
pos = zero = outside = 0
for w in range(2,N):
    for v in range(1,w):
        d = v+w+1-r
        if d<2:
            outside += 1
            continue
        direct = sum(A[v][i]*A[w+1][d-i]-A[v+1][i]*A[w][d-i]
                     for i in range(max(0,d-w-1),min(v+1,d)+1))
        shifted = sum(A[v][i]*B(w,d-i)-B(v,i)*A[w][d-i]
                      for i in range(max(1,d-w),min(v,d-1)+1))
        assert direct==shifted
        assert (direct==0 if d==2 else direct>0)
        pos += direct>0
        zero += direct==0
print("Independent full ordered convolutions at r=130 for 2<=m<=n<=259:",
      dict(positive=pos,zero_at_d2=zero,outside_support=outside))
```
