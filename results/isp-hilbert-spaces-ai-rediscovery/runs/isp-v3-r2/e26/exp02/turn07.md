```python
from fractions import Fraction as F
from collections import defaultdict

# Check the fresh-scale repair identities on arbitrary (not one-site) old
# heads, including nonzero old mass at head 0. Keep old-old, mixed, and
# tag-tag coefficients separate so no numerical square roots are needed.
def check(D):
    L = 81*D
    S,E = [1],[0]
    for k in range(1,L+1):
        u,p = k,1
        while u%3 == 0:
            u,p = u//3,3*p
        S.append(S[-1]*(1 if u%3 == 1 else -1))
        E.append(E[-1]+p)
    x = [((i%D)**2+5*(i%D)+3)%13-6 for i in range(L)]
    def moments(g,n):
        A,B,C = defaultdict(int),defaultdict(int),defaultdict(int)
        # Wrapped L-paths have one unresolved higher weight of mean zero.
        for i in range(L-n):
            j = L-1-i-n
            s = S[i+n]*S[i]*S[n]
            k = E[i+n]-E[i]-E[n]
            A[k] += s*x[i]*x[j]
            B[k] += s*(x[i]*g[j]+g[i]*x[j])
            C[k] += s*g[i]*g[j]
        def avg(col):
            return sum(F(v, L*(1<<k)) for k,v in col.items() if v)
        return avg(A),avg(B),F(27*D,2)*avg(C)
    for N in range(2,(D-1)//2,2):
        t = D-1-N
        for sign in (-1,1):
            g = [(int(i%D==0)+sign*int(i%D==t))*(1,-2,1)[i//(27*D)]
                 if (i//D)%27 == 13 else 0 for i in range(L)]
            for n in range(D):
                a,b,c = moments(g,n)
                assert b == 0
                assert c == 2*sign*int(n==N)+int(n==D-1)
                if n==D-1: assert a == F(x[0]**2,D)
            oldN = moments(g,N)[0]
            for q,r in ((2,F(1,3)),(6,F(1,3)),(8,F(1,9))):
                assert moments(g,q*D+N) == (r*oldN,0,0)
    print("fresh-scale low shell and three exact untouched copies checked at D =",D)

for D in (9,27):
    check(D)

# If successive fresh scales grow by >=81, the four child indices of
# different repairs are disjoint. No later operation changes an earlier
# child below its scale except by targeting that very child.
birth = F(1,2)+2*F(1,3)+F(1,9)
print("mandatory child mass / repaired mass >=",birth)
print("minimum budget in units of root defect to repair through depth 5:",
      sum(birth**j for j in range(6)))
```
