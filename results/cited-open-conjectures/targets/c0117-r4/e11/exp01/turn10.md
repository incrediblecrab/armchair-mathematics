```python
from math import comb, factorial, prod
from fractions import Fraction as Fr
from collections import Counter, defaultdict

# Reduce the latest first-hit group (theta,phi)=(0,1) to moments at
# width j=k-1 only. Write T(p)=p+(1,) in column-height coordinates.
# For mu of size s-1, the marked upper endpoint is exactly T(mu).
# Use the hook formula to bound the one new two-step moment.
S, K = 320, 45
Tmax = S+K+2
C, E = [], []
for n in range(Tmax+1):
    b = [comb(n,i) for i in range(n+1)]
    C.append([x*x for x in b])
    E.append([x*(x-(b[i-1] if i else 0)) for i,x in enumerate(b)])
F = [[1]+[0]*Tmax,[1]*(Tmax+1)]
for j in range(1,K):
    prev,cur = F[-2:]
    nxt = []
    for n in range(len(cur)-1):
        z = sum(e*cur[i]*cur[n+1-i] for i,e in enumerate(E[n]) if e)
        z -= sum(C[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1) if prev[i])
        nxt.append(z)
    F.append(nxt)
h = [[0]+[F[j][s]-F[j-1][s] for j in range(1,K+1)] for s in range(S+3)]
assert all(F[2][s] == comb(2*s,s)//(s+1) for s in range(S+3))

# With weight (f^p)^2 and Z=f^T(p)/f^p, store the unnormalized
# zeroth, first, and second moments of Z, using the checked DU recursion.
mom = {}
for s in range(1,S+1):
    q = Y = 0
    for j in range(1,min(K,s)+1):
        H,L = h[s][j],h[s][j-1]
        Q,Q1 = h[s+1][j]-L,h[s+2][j]-h[s+1][j-1]
        g = s*H+q-Q
        M = H*Q1-h[s+1][j]*Q
        base = ((s+1)*H+g-q)*L+(2*g-q)*q
        delta,rem = divmod(M+g*g-base,H)
        assert not rem
        q,Y = g,Y+delta
        mom[s,j] = H,H+q,H+2*q+Y

# Independent integer check against every actual latest cohort through 25.
N = 25
rows = [{():1}]
for n in range(1,N+3):
    nxt = defaultdict(int)
    for p,f in rows[-1].items():
        nxt[p+(1,)] += f
        for i,x in enumerate(p):
            if not i or x<p[i-1]:
                nxt[p[:i]+(x+1,)+p[i+1:]] += f
    assert sum(x*x for x in nxt.values())==factorial(n)
    rows.append(nxt)

counts = defaultdict(Counter)
first = {}
slices = defaultdict(lambda: defaultdict(list))
def rec(name,num,den,s,k):
    counts[name][(num>0)-(num<0)] += 1
    if num<0:
        first.setdefault(name,(s,k,Fr(num,den)))
        slices[name][s].append(k)

for s in range(2,S+1):
    for j in range(1,min(s-1,K)+1):
        k=j+1
        L0,A0,V0 = mom[s-1,j]
        L,A,V = mom[s,j]
        # a=A0/L0, b=A/L, c=V/L. The latest signed group divided by
        # L0*L is a*(s+1+b-c)-s*b+(2*b-1)*d,
        # where d=E_{s-1,j}[f^T(T(p))/f^p].
        base = A0*((s+1)*L+A-V)-s*A*L0
        coef = 2*A-L
        assert coef>0

        # Set x_i=p_i+j-i (1-based i). Then
        # (f^TT/f) / Z^2 = (s+1)/(2s) prod_i (x_i+1)^2/[x_i(x_i+2)].
        # The log of each factor is convex for x>0. The balanced
        # column-height partition minimizes the product by majorization.
        u,r = divmod(s-1,j)
        xx = [u+(i<r)+j-1-i for i in range(j)]
        num = (s+1)*prod((x+1)**2 for x in xx)
        den = 2*s*prod(x*(x+2) for x in xx)

        if s<=N:
            parents = [(p,f) for p,f in rows[s-1].items() if len(p)==j]
            D = sum(f*rows[s+1][p+(1,1)] for p,f in parents)
            assert D*den>=num*V0
            Hr=gr=qr=0
            for p,f in parents:
                t=p+(1,)
                ft=rows[s][t]
                Hr+=f*ft
                gr+=f*(rows[s+1][t+(1,)]-ft)
                qr+=f*(s*f-ft)
            q,Y = A-L,V-2*A+L
            direct = Hr*((s+1)*L-Y)+gr*(L+2*q)-qr*(L+q)
            assert direct==base+coef*D
            rec("actual latest group (direct only)",direct,L*L0,s,k)

        # Test both the two-moment bound and its simpler Jensen version.
        for name,cn,cd,mn,md in (
            ("uncorrected second moment",s+1,2*s,V0,1),
            ("balanced correction, second moment",num,den,V0,1),
            ("balanced correction, first moment squared",num,den,A0*A0,L0),
        ):
            z=base*cd*md+coef*cn*mn
            rec(name,z,L*L0*cd*md,s,k)
            if name=="balanced correction, second moment" and (s,k) in (
                (2,2),(5,3),(105,16),(170,18),(240,21),(320,24),(320,25)):
                print((s,k),"floor(1000 * latest lower bound/(L0*L)) =",
                      1000*z//(L*L0*cd*md))

print("2<=k<=min(s,%d), s<=%d; direct checks s<=%d" % (K+1,S,N))
for name,c in counts.items():
    fail=first.get(name)
    print(name,"(negative,zero,positive)",tuple(c[i] for i in (-1,0,1)),
          "first negative (s,k,floor(1000*normalized bound))",
          None if fail is None else (fail[0],fail[1],(1000*fail[2])//1))
    if fail:
        for s in (40,80,160,240,320):
            print("  s =",s,"failed widths =",slices[name][s])
```
