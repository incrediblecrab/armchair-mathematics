```python
from math import isqrt
from collections import Counter

H = 1873

def comparator(n):
    return max((j-1)**(n-2*j-2) for j in range(3,(n-2)//2+1))

def remaining(n, M):
    for k in range(min(11,(n-6)//2)+1):
        if k >= 3:
            t = isqrt(10**8*(k+2))-20610
            K = 1 + (10**8*(k+2)+t*t-1)//(t*t)
            u = k+2+(k==3)
        for m in range((n-6)//2-k+1):
            d = n-2*k-2*m-3
            if k <= 2:
                a,b = [(5,3),(18,5),(43,10)][k]
                D = d+2*m+1+(m==0)
                if 16*(a-b)**4*b**(D-1)*M > (H*n*D)**2*a**(D+3):
                    continue
            elif M > (H*K)**2*u**(d-1):
                continue
            imax = (d-1)//2
            seq = ([m] if 1<=m<=imax else []) + [i for i in range(1,imax+1) if i!=m]
            for i in seq:
                if k >= 3:
                    if i < m:
                        C,ex = 8,2*i+1
                    elif i == m:
                        C,ex = 4,2*i+3
                    else:
                        C,ex = (5 if k>=4 else 64),2*m+1
                    if M > (C*H*K)**2*u**ex:
                        continue
                yield k,m,d,i

def above(s, a, b):
    # At x=a/b>0 eliminate the pendant leaves, whose pivots are
    # positive. Multiply the remaining tridiagonal matrix by a*b:
    # diagonal a^2-s_j*b^2, off-diagonal -a*b. Its negative inertia
    # is the number of adjacency eigenvalues strictly above x.
    aa,bb,ab2 = a*a,b*b,(a*b)**2
    prev,cur,last,changes = 0,1,1,0
    for v in s:
        prev,cur = cur,(aa-v*bb)*cur-ab2*prev
        if cur:
            sg = 1 if cur>0 else -1
            changes += sg != last
            last = sg
    return changes

def race(s, M):
    # Rank j is in [(cell_j)*U/b,(cell_j+1)*U/b].
    # Refine both ranks only until an exact comparison is decided.
    U = max(s)+3
    c1=c2=0
    b=1
    for level in range(1,161):
        b *= 2
        a1 = (2*c1+1)*U
        a2 = (2*c2+1)*U
        t1 = above(s,a1,b)
        t2 = t1 if a1==a2 else above(s,a2,b)
        c1 = 2*c1+(t1>=1)
        c2 = 2*c2+(t2>=2)
        lo,hi = (c1-c2-1)*U,(c1-c2+1)*U
        rhs = (H*b)**2
        if lo>0 and M*lo**2 > rhs:
            return True,level
        if M*hi**2 < rhs:
            return False,level
    raise ArithmeticError(("undecided",s,lo,hi,b))

tested = Counter()
missed = []
levels = Counter()
for n in range(35,90):
    M = comparator(n)
    for k,m,d,i in remaining(n,M):
        s = [0]*(d+2*m+2)
        s[m]=s[m+d]=k
        s[m+i]=1
        passed,lev = race(s,M)
        tested[n] += 1
        levels[lev] += 1
        if not passed:
            missed.append((n,k,m,d,i))
assert sum(tested.values()) == 38929
print("Rational inertia comparisons:",sum(tested.values()),
      "above 1873/sqrt(M):",sum(tested.values())-len(missed),
      "largest bisection depth:",max(levels))
print("Below comparison bound; need actual comet gap:",len(missed),missed)
```
