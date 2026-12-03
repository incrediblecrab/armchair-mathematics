```python
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm

# Cover part of the still-inconclusive (r,M) region simultaneously across
# all ranks. Keep the equal-total-shift expansion: first certify its unit-
# jump sector, then independently run the same certificate on the actual
# moments from (8.4). No large-M extrapolation is used here.
K = 384

def direct(n):
    v = [1,0,0,0,0]
    for h in range(1,n+1):
        a,b = n+1-h,2*h
        v = [a*v[k]+(b*v[k-1] if k else 0) for k in range(5)]
    return tuple(v)  # t=2y

def unit_moments():
    # Physical unit-only model: d/dz=e^x(1+A exp(px))d/dx,
    # p=1-2y, A=2y-8y^3-8y^4. Index d is total shift.
    w = [[int(d==0 and k==0) for k in range(5)] for d in range(5)]
    out = []
    for n in range(1,K+2):
        out.append(tuple(sum(row[k] for row in w) for k in range(5)))
        if n==K+1: break
        v = [[(n+d)*row[k]-(2*d*row[k-1] if k else 0)
              for k in range(5)] for d,row in enumerate(w)]
        w = [row.copy() for row in v]
        for d in range(1,5):
            for k in range(d,5):
                w[d][k] += 2*v[d-1][k-1]
                if k>=3: w[d][k] -= 8*v[d-1][k-3]
                if k>=4: w[d][k] -= 8*v[d-1][k-4]
    return out

def convolution(v,w,k):
    return sum(v[i]*w[k-i] for i in range(k+1))

def stieltjes(mom):
    # Compute the Stieltjes-fraction jets by peeling Dyck path tableaux.
    # R[n,0]=moment[n], R[n,k+1]=R[n+1,k]-alpha[k]*R[n+1,k-1].
    # We store R[n,k]/R[0,k](0), so nontrivial divisions are only by
    # alpha[k](0)=ceil(k/2). Scale y by S to allow exact integer division.
    S = lcm(*range(1,K+6))
    for n,row in enumerate(mom):
        fact = factorial(n)
        for k,b in enumerate(row):
            if (b*S**k)%fact:
                S = lcm(S,fact//gcd(fact,b))
    one = (1,0,0,0,0)
    old = None
    col = [tuple(b*S**k for k,b in enumerate(row)) for row in mom]
    norm = (0,0,0,0,0)
    alphas = []
    for j in range(1,K+1):
        base = (j+1)//2
        a,b,c,d,e = norm
        nxt = []
        for n in range(1,len(col)):
            f,g,h,i,k = col[n]
            if old is not None:
                v,w,x,y,z = old[n]
                f -= a*v
                g -= b*v+a*w
                h -= c*v+b*w+a*x
                i -= d*v+c*w+b*x+a*y
                k -= e*v+d*w+c*x+b*y+a*z
            entry = (f,g,h,i,k)
            assert all(v%base==0 for v in entry),(j,n,"inexact division")
            nxt.append(tuple(v//base for v in entry))
        old,col = col,nxt
        assert old[0][0]==col[0][0]==1
        q = [1]
        for k in range(1,5):
            q.append(col[0][k]-sum(old[0][i]*q[k-i] for i in range(1,k+1)))
        norm = tuple(q)
        alphas.append(tuple(F(q[k],(2*S)**k) for k in range(5)))
    return alphas  # alpha_j(t)/alpha_j(0), back in t

def logs(v):
    u = [F(0)]
    for k in range(1,5):
        u.append(v[k]-sum(i*u[i]*v[k-i] for i in range(1,k))/k)
    return u

def floor1000(v):
    return (1000*v.numerator)//v.denominator

def certificate(alpha,name):
    # Every monomial of a Hankel minor in the S-fraction network has
    # exactly D downsteps. If its maximum height is h, it uses heights
    # 1,...,h at least once each. Positive constant weights factor out.
    # Write S_j=[t^j]log(path weight/path weight(0)), A=S_1.
    # Exactly 24*c4/w0 = A^4+12*A^2*S_2+12*S_2^2+24*A*S_3+24*S_4.
    ls = [logs(v) for v in alpha]
    assert all(v[1]>0 for v in ls)
    for lowerD in (8,56):
        sums = [F(0)]*5
        slopes = [None]*5
        mina = None
        failures = []
        worst = None
        for h,row in enumerate(ls,1):
            for k in range(1,5): sums[k]+=row[k]
            mina = min(mina,row[1]) if mina is not None else row[1]
            for k in (2,3,4):
                x = row[k]/row[1]
                slopes[k] = min(slopes[k],x) if slopes[k] is not None else x
            # Mandatory heights are retained exactly; the rest give
            # S_k >= slopes[k]*A+b[k]. Drop only the nonnegative square.
            b = [0,0]+[sums[k]-slopes[k]*sums[1] for k in (2,3,4)]
            A0 = sums[1]+max(0,lowerD-h)*mina
            poly = [24*b[4],24*(b[3]+slopes[4]),12*b[2]+24*slopes[3],
                    12*slopes[2],1]
            shifted = [sum(comb(i,j)*poly[i]*A0**(i-j) for i in range(j,5))
                       for j in range(5)]
            if shifted[0]<=0 or min(shifted)<0: failures.append(h)
            # Round DOWN only for printing; all comparisons above are exact.
            val = shifted[0]/A0**4
            if worst is None or val<worst[0]: worst=(val,h)
        print(name,"D >=",lowerD,"max height <=",K,
              "uncertified heights",failures,
              "smallest constant-margin ratio (floor in thousandths, height)",
              (floor1000(worst[0]),worst[1]),flush=True)
    for h in (1,2,3,4,16,64,128,K):
        # Display low-height values exactly, then outward integer intervals
        # for scaled log-jets to avoid printing enormous fractions.
        if h<=4:
            print(name,"h",h,"normalized alpha",tuple(map(str,alpha[h-1])),flush=True)
        else:
            print(name,"h",h,"floors of 1000*logjet[k]/h^(k-1), k=1..4",
                  [floor1000(ls[h-1][k]/h**(k-1)) for k in range(1,5)],flush=True)

pure = unit_moments()
actual = [direct(n) for n in range(K+1)]
# Check that the isolated mixed correction and the physical row factor
# are restored with the correct sign on the difficult N=(4,5) example.
def quartic_pair(rows,n,m):
    return F(convolution(rows[n-1],rows[m],4)-convolution(rows[m-1],rows[n],4),16)
n,m = 4,5
w0 = (m-n)*factorial(n-1)*factorial(m-1)
c1 = F(convolution(actual[n-1],actual[m],1)-convolution(actual[m-1],actual[n],1),2)
q0,q = quartic_pair(pure,n,m),quartic_pair(actual,n,m)
# (1+t)^B/(1+A)^B = 1+B*t^3-B*t^4/2 mod t^5, B=1 here.
assert q==q0+F(1303,6)*w0+c1-F(w0,2)==33231
print("N=(4,5): physical unit-only, mixed residue, row-factor correction, full",
      q0,F(1303,6)*w0,c1-F(w0,2),q,flush=True)
for name,rows in (("unit-only",pure),("defining product",actual)):
    certificate(stieltjes(rows),name)
```
