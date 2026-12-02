```python
from math import comb, prod
from collections import Counter

# Test all slices at once: q=2+i, N=q^r(1+j), L=q^c=q(1+h).
# All admissible i,j,h are nonnegative integers. Nonnegative mixed
# forward differences at the origin certify positivity on this grid.
def make_weights(r, q):
    R = r-1
    P = [prod(q**i-1 for i in range(1,d+1)) for d in range(R+1)]
    D = q**comb(R,2)*P[R]
    full = (1<<R)-1
    rows = [Counter() for _ in range(R//2+1)]
    for S in range(1<<(R-1)):
        if S & (S<<1):
            continue
        U = full ^ S
        T = U
        row = rows[S.bit_count()]
        while T:
            ranks = [i+1 for i in range(R) if T>>i & 1]
            t,m = ranks[0],ranks[-1]
            den = prod(P[b-a] for a,b in zip([0]+ranks,ranks))
            w, rem = divmod(q**(comb(R,2)-comb(m,2))*P[R], den)
            assert rem == 0
            row[t,m] += (-1)**((U^T).bit_count()) * w
            T = (T-1)&U
        row[0,0] += (-1)**U.bit_count()*D
    return rows

def discriminant(g):
    a,b,c = g[:3]
    if len(g)==3:
        return b*b-4*a*c
    d=g[3]
    return (b*c)**2+18*a*b*c*d-27*(a*d)**2-4*a*c**3-4*d*b**3

def diffs(v):
    v=list(v)
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

def experiment(r):
    R=r-1
    e=2 if r==6 else 4  # discriminant is homogeneous of this degree
    d=e*R
    # In a flag of largest rank m and rank increments d_i, the weight
    # before the N,L factors is q^(C(R,2)-C(m,2))*P[R]/prod(P[d_i]).
    # P[m]/prod(P[d_i]) is a Gaussian multinomial, hence polynomial.
    # Its weight has degree <= R^2-C(m,2)-m. The remaining factors
    # have q-degree <= R+r*m, maximizing the total at m=R.
    degq=e*(3*R*(R+1)//2)
    cols=[[] for _ in range((d+1)**2)]
    for i in range(degq+1):
        q=2+i
        Q=[q**u for u in range(r+1)]
        rows=make_weights(r,q)
        Ls=[q*(1+h) for h in range(d+1)]
        lp=[[L**u for u in range(R+1)] for L in Ls]
        layer=[]
        for j in range(d+1):
            N=Q[r]*(1+j)
            A=[1]
            for u in range(R):
                A.append(A[-1]*(N-Q[u]))
            at_j=[]
            for h,L in enumerate(Ls):
                pw=lp[h]
                F={(0,0):pw[R]}
                B=1
                for t in range(1,R+1):
                    B*=N-L*Q[t-1]
                    v=pw[R]*A[t]-pw[R-t]*B
                    for m in range(t,R+1):
                        F[t,m]=v
                        v*=N-Q[m]
                g=[sum(w*F[key] for key,w in row.items()) for row in rows]
                at_j.append(discriminant(g))
            layer.append(diffs(at_j))
        for h,col in enumerate(zip(*layer)):
            for j,a in enumerate(diffs(col)):
                cols[j*(d+1)+h].append(a)
    counts=Counter()
    first_neg=[]
    origin=cols[0][0]
    for v,col in enumerate(cols):
        j,h=divmod(v,d+1)
        for i,z in enumerate(diffs(col)):
            counts[(z>0)-(z<0)]+=1
            if z<0 and len(first_neg)<6:
                first_neg.append((i,j,h))
    print("r =",r,"degree bounds (q,N/q^r,L/q) =",(degq,d,d),
          "Newton coefficient counts by sign =",dict(counts),
          "constant =",origin,"first negative indices =",first_neg,flush=True)

for r in (6,7):
    experiment(r)
```
