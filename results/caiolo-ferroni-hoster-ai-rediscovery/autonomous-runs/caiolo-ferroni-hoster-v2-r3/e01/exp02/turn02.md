```python
from functools import cache
from math import comb, factorial, prod

@cache
def G(q,n,t):
    if t<0 or t>n: return 0
    if t==0 or t==n: return 1
    return G(q,n-1,t-1)+q**t*G(q,n-1,t)

@cache
def flags(r):
    full=(1<<(r-1))-1
    ans=[]
    for T in range(full+1):
        ranks=tuple(i for i in range(1,r) if T>>(i-1)&1)
        w=[0]*((r-1)//2+1)
        for S in range(1<<(r-2)):
            if (S & (S<<1)) or (T&S): continue
            w[S.bit_count()]+=(-1)**((full^S^T).bit_count())
        ans.append((ranks,w))
    return ans

def newton(xs):
    ans=[]
    while xs:
        ans.append(xs[0])
        xs=[b-a for a,b in zip(xs,xs[1:])]
    return ans

def summarize(C):
    bad=[i for i,v in enumerate(C) if v<0]
    return (len(C),sum(v>0 for v in C),len(bad),bad[:4])

# Rank six: clear the common positive denominator d5, then certify
# its squared multiple of the discriminant in the integer Newton basis.
@cache
def weights6(q):
    d=[1]
    for i in range(1,6): d.append(d[-1]*(q**i-1))
    W={}
    for ranks,w in flags(6):
        if not ranks:
            key=(0,0)
        else:
            key=(ranks[0],ranks[-1])
        den=prod(d[b-a] for a,b in zip((0,)+ranks,ranks))
        factor,rem=divmod(d[5],den)
        assert not rem
        row=W.setdefault(key,[0]*3)
        for j in range(3): row[j]+=factor*w[j]
    return W

def scaled6(q,U,V,s):
    # s=None: q^s=q^5 U, q^n=q^6 UV. Fixed s<=4: q^n=q^6 U.
    Z=U*V
    X=[q**(6-i)*Z-1 for i in range(5)]
    Y=[q**(5-i)*U-1 for i in range(5)] if s is None else [
        q**(s-i)-1 if i<=s else 0 for i in range(5)]
    W=weights6(q)
    g=list(W[0,0])
    for t in range(1,6):
        h=prod(X[:t])-prod(Y[:t])
        for m in range(t,6):
            if m>t: h*=X[m-1]
            w=W[t,m]
            for j in range(3): g[j]+=w[j]*h
    return g

print("Rank 6: s, Delta_scaled at origin, (#Newton coefficients, positive, negative, first negative indices)")
for s in (0,1,2,3,4,None):
    layers=[]
    for q in range(2,63):
        slab=[]
        for U in range(1,12):
            row=[]
            for V in range(1,12 if s is None else 2):
                a,b,c=scaled6(q,U,V,s)
                row.append(b*b-4*a*c)
            slab.append(newton(row))
        layers.append([v for col in zip(*slab) for v in newton(list(col))])
    C=[v for col in zip(*layers) for v in newton(list(col))]
    print(s,C[0],summarize(C),flush=True)

# Rank seven: certify Gamma(-2p/5)<0<Gamma(-p) for all sufficiently
# large p and 0<=k<p. Use k=p*w/(1+w), with w>=0, not sampled k.
def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): C[i+j]+=a*b
    return C

@cache
def vand_signs(p):
    # A contribution of (-1)^j binom(k,j); include empty flag only for j=0.
    byj=[[0]*4 for _ in range(7)]
    for ranks,w in flags(7):
        ext=prod(G(p,7-a,b-a) for a,b in zip(ranks,ranks[1:]))
        for j in range(7):
            count=G(p,7-j,ranks[0])*ext if ranks else int(j==0)
            for i in range(4): byj[j][i]+=w[i]*count
    out=[[0]*7 for _ in range(2)]
    for j,g in enumerate(byj):
        B=[(-1)**j*(720//factorial(j))]
        for i in range(j): B=mul(B,[-i,p-i])
        for i in range(6-j): B=mul(B,[1,1])
        for row,e in zip(out,(-sum(g[i]*(-2*p)**i*5**(3-i) for i in range(4)),
                              sum(g[i]*(-p)**i for i in range(4)))):
            for h,b in enumerate(B): row[h]+=e*b
    return tuple(out[0]+out[1])

# A flag polynomial has p-degree <=21 before substituting k; at most
# 6 more powers come from k, and 3 from the evaluation of Gamma.
for P in (11,17,31,61,101,251,501,1001):
    rows=[vand_signs(p) for p in range(P,P+31)]
    cols=[newton(list(col)) for col in zip(*rows)]
    C1=sum(cols[:7],[]); C2=sum(cols[7:],[])
    print("Vandermonde threshold, summaries (-Gamma(-2p/5), Gamma(-p)), constants:",
          P,summarize(C1),summarize(C2),C1[0],C2[0],flush=True)
    if min(C1+C2)>=0 and min(C1[0],C2[0])>0:
        break
```
