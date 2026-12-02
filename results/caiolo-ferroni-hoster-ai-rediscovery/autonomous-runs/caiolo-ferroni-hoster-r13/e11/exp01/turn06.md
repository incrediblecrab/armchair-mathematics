```python
from collections import Counter
from math import gcd

def local_data(q, N):
    L = [(q**j-1)//(q-1) for j in range(N+1)]
    eta = (-1)**((q-1)//2)
    pts, covers, down = {}, {}, {}
    for j in range(N+1):
        for h in range(j+1):
            k = j-h
            for e in ((1,-1) if k else (1,)):
                T = j,h,e
                if k == 0:
                    i = p = m = 0
                elif k % 2:
                    a = e*eta**(k//2)*q**(k//2)
                    i,p,m = L[k-1], (q**(k-1)+a)//2, (q**(k-1)-a)//2
                else:
                    a = e*eta**(k//2)*q**(k//2-1)
                    i,p,m = L[k-1]+a, (q**(k-1)-a)//2, (q**(k-1)-a)//2
                pts[T] = L[h]+q**h*i, q**h*p, q**h*m
                C = covers[T] = {U:c for U,c in [
                    ((j-1,h-1,e),L[h]*q**k), ((j-1,h+1,e*eta),i),
                    ((j-1,h,e),p), ((j-1,h,-e),m)] if c}
                row = Counter()
                for U,c in C.items():
                    for V,v in down[U].items():
                        row[V] += c*v
                for V,v in row.items():
                    row[V],rem = divmod(v,L[j-V[0]])
                    assert not rem
                row[T] = 1
                down[T] = dict(row)

    # Count symmetric j-by-j Gram matrices of each type by bordering.
    grams = {(0,0,1):1}
    for j in range(N):
        row = Counter()
        for (u,h,e),v in grams.items():
            if u != j:
                continue
            k = j-h
            row[j+1,h+1,e] += v*q**k
            for s in (1,-1):
                row[j+1,h,e*s] += v*q**k*((q-1)//2)
            if h:
                row[j+1,h-1,e*eta] += v*(q**h-1)*q**(k+1)
        assert sum(row.values()) == q**((j+1)*(j+2)//2)
        grams.update(row)
    return pts,covers,down,grams

def local_aug(mask,pts,covers,down):
    cnt = {T:sum(v for j,v in enumerate(p) if mask>>j&1) for T,p in pts.items()}
    F = {}
    for T,row in down.items():
        n = T[0]
        if n == 0:
            F[T] = (1,)
            continue
        if any(cnt[u]==cnt[T] for u in covers[T]):
            continue
        S = [[0]*(j//2+1) for j in range(n)]
        for U,c in row.items():
            if U in F:
                for i,v in enumerate(F[U]):
                    S[U[0]][i] += c*v
        p,g = [],[]
        for s in S:
            for i,v in enumerate(g):
                s[i] -= v
            for i,v in enumerate(p):
                s[i+1] -= v
            p,g = g,s
        a = g+[0]*(1+n//2-len(g))
        for i,v in enumerate(p):
            a[i+1] += v
        F[T] = tuple(a)
    return F

def val(f,t):
    a,b = t
    v,den = f[-1],1
    for c in reversed(f[:-1]):
        den *= b
        v = den*c-a*v
    return v

grid = []
for k in range(-18,20):
    for j in range(64):
        a,b = (64+j)<<max(0,k),64<<max(0,-k)
        c = gcd(a,b)
        grid.append((a//c,b//c))

def select_cuts(f):
    d = len(f)-1
    assert f[0]>0 and f[-1]>0
    bands = [[(0,1)]]
    for t in grid:
        v = val(f,t)
        if v:
            if (v>0) != (len(bands)%2==1):
                bands.append([])
            bands[-1].append(t)
    if len(bands)!=d+1:
        return None
    return [(0,1)]+[b[len(b)//2] for b in bands[1:-1]]+[bands[-1][min(64,len(bands[-1])-1)]]

def high_quotient(q,mask,data,Rmax=23):
    pts,covers,down,grams = data
    F = local_aug(mask,pts,covers,down)
    freqs = [Counter() for j in range(Rmax+1)]
    for T,f in F.items():
        freqs[T[0]][f] += grams[T]
    weighted = [[sum(m*f[i] for f,m in freq.items()) for i in range(j//2+1)]
                for j,freq in enumerate(freqs)]
    J = [j*(j+1)//2 for j in range(Rmax+1)]
    gl = [1]
    for j in range(1,Rmax+1):
        gl.append(gl[-1]*q**(j-1)*(q**j-1))

    thresholds,details = [],{}
    for R in range(4,Rmax+1):
        cuts = select_cuts(weighted[R])
        if cuts is None:
            thresholds.append("limit not separated on grid")
            continue
        terms = []
        for idx,(a,b) in enumerate(cuts):
            sg = (-1)**idx
            U,V = [],[]
            for j in range(R+1):
                v = [m*val(f,(a,b)) for f,m in freqs[j].items()]
                U.append(sum(v))
                V.append(sum(abs(y) for y in v))
            B = [1,1]
            for i in range(2,R+1):
                B.append((1 if i%2 else b)*B[-1]+a*B[-2])
            M = [B[R-j]*(b if R%2==0 and j%2 else 1) for j in range(R)]
            assert sg*U[R]>0
            terms.append((sg,U,V,M))

        # In dimension n with nondegenerate quotient dimension k, for each
        # fixed symmetric j-by-j matrix D, let N(D) count independent
        # ordered j-tuples with Gram D. Its uniform reference value is
        # A_j=q^(nj-J[j]). For k>=K>=2R+6, |N(D)/A_j-1| <= 1/I:
        #
        # Character orthogonality on symmetric matrices bounds the relative
        # error for ALL tuples by sum_{h>=1} q^((j+1-k/2)h). Indeed a
        # rank-h Fourier character has normalized Gauss sum of magnitude
        # q^(-kh/2), and there are at most q^((j+1)h) such characters.
        # Removing tuples with a kernel line adds at most
        # [j]_q q^(j-n)(1+epsilon) relative error, by applying the all-tuple
        # bound in dimension j-1 to the induced Gram on the quotient.
        def works(K):
            I = q**(K//2-R-2)
            ed = q**(K//2-R-1)-1
            L = (q**R-1)//(q-1)
            assert I*(q**(K-R)+L*(ed+1)) <= ed*q**(K-R)
            A = [q**(j*K-J[j])*(gl[R]//gl[j]) for j in range(R+1)]
            for sg,U,V,M in terms:
                margin = (sg*I*U[R]-V[R])*A[R]
                if margin<=0:
                    return False
                debt = sum(max(0,V[j]-sg*(-1)**(R-j)*I*U[j])*M[j]*A[j]
                           for j in range(R))
                if debt>=margin:
                    return False
            # At n>K all A_j/A_R for j<R decrease. This covers all b=n-k,
            # both discriminants, and every k>=K, not only diagonal samples.
            return True

        for K in range(2*R+6,161,2):
            if works(K):
                thresholds.append(K)
                if R==23:
                    details = dict(K=K,cuts=cuts)
                break
        else:
            thresholds.append("error bound insufficient")
    print("UNBOUNDED QUOTIENT q,mask",q,mask,"K for r=5..24",thresholds,flush=True)
    if mask==2 and details:
        print("square-only rank24 certificate",q,details,flush=True)

for q in (3,5,7):
    data = local_data(q,23)
    for mask in (2,1,3,6,7):
        high_quotient(q,mask,data)
```
