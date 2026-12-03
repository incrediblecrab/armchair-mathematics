```python
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

N, KMAX = 1200, 6
R, t, z = ring("t,z", ZZ)

def gessel(k):
    # t=1/x, z=I_1(2x)/I_0(2x); entries below are I_j(2x)/I_0(2x).
    v = [R.one, z]
    for j in range(1, k-1):
        v.append(v[-2] - j*t*v[-1])
    B = [[v[abs(i-j)] for j in range(k)] for i in range(k)]
    prev = R.one
    for i in range(k-1):
        pivot = B[i][i]
        for a in range(i+1, k):
            for b in range(i+1, k):
                B[a][b] = (pivot*B[a][b] - B[a][i]*B[i][b]).exquo(prev)
        prev = pivot
    terms = [(j,b,int(c)) for (j,b),c in B[-1][-1].items()]
    J = max(j for j,b,c in terms)

    # E[l][b] = l! [x^l] I_0(2x)^(k-b) I_1(2x)^b.
    E = [[1]+[0]*k]
    for l in range(1,2*N+J+1):
        old = E[-1]+[0]
        row = []
        for b in range(k+1):
            u, rem = divmod(2*l*((k-b)*old[b+1]+b*old[b-1]), l+b)
            assert rem == 0
            row.append(u)
        E.append(row)
    F, central = [], 1
    for n in range(N+1):
        # Common denominator (2n+J)!/(n!)^2.
        scale = [1]*(J+1)
        for j in range(J-1,-1,-1):
            scale[j] = scale[j+1]*(2*n+j+1)
        num = sum(c*scale[j]*E[2*n+j][b] for j,b,c in terms)
        val, rem = divmod(num,central*scale[0])
        assert rem == 0
        F.append(val)
        central = central*2*(2*n+1)//(n+1)
    return F

F = {1:[1]*(N+1)}
A = {1:[0]+[1]*N}
cut = {1:1}
for k in range(2,KMAX+1):
    f = F[k] = gessel(k)
    a = A[k] = [x-y for x,y in zip(f,F[k-1])]
    assert a[:k] == [0]*k and a[k] == 1
    if k == 2:
        assert all(f[s] == comb(2*s,s)//(s+1) for s in range(30))
    if k == 3:
        assert a[3:11] == [1,9,61,381,2332,14337,89497,569794]
    h = [x*w-y*y for x,y,w in zip(f,f[1:],f[2:])]
    L, C = k*k*(k-1)**2, k**4+(k-1)**4
    s = next((s for s in range(len(h)-1)
              if h[s] > C*L**s and h[s+1] >= L*h[s]),None)
    if s is None:
        print("Increase moment range for k =",k,flush=True)
        break
    bad = [i for i in range(k,s) if a[i]*a[i+2] < a[i+1]**2]
    cut[k] = 1+max([k-1]+bad)
    print("moment k,s,floor(1e6*H/bound),floor(1e6*Hnext/(L*H)),"
          " exact-LIS ratio cutoff:",k,s,10**6*h[s]//(C*L**s),
          10**6*h[s+1]//(L*h[s]),cut[k],flush=True)

    if k < 3:
        continue
    d = k+1
    M = max(cut.values())  # paired-split proof applies for m >= M+1
    base = (k-1)**2
    # After M, all lower columns have successive ratio <= base:
    # their ratios are nondecreasing and A[n,j] <= j^(2n).
    # All A[m,i] are nondecreasing in m by prepending the largest.
    def loss(m,n):
        return sum(A[d-j][m]*A[j][n] for j in range(1,k))
    T = next((n for n in range(M,N)
              if a[n+1] >= base*a[n] and a[n+1]-a[n] > loss(M,n)),None)
    if T is None:
        print("Increase row-tail range for degree",d,flush=True)
        continue
    neg = zero = pos = 0
    firstzero = smallest = None
    for m in range(2,M+1):
        for n in range(m,T):
            D = sum(A[d-j][m-1]*A[j][n+1] - A[d-j][m]*A[j][n]
                    for j in range(1,k+1))
            if D < 0:
                print("NEGATIVE FULL COEFFICIENT",m,n,d,D,flush=True)
                raise SystemExit
            if D == 0:
                zero += 1
                if firstzero is None:
                    firstzero = (m,n)
            else:
                pos += 1
                if smallest is None or D < smallest[0]:
                    smallest = (D,m,n)
    print("degree,M,T,finite zeros,finite positives,first zero,"
          "smallest positive (D,m,n):",d,M,T,zero,pos,firstzero,smallest,
          "tail floor(1e6*increment/loss):",10**6*(a[T+1]-a[T])//loss(M,T),
          flush=True)
```
