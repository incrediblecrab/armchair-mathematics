```python
from itertools import product
from collections import Counter
import numpy as np

# p=b-t, P=abs(p), and d=(t-s-P, t-c-P, a-t-P).
# In the reverse-Pieri interval use y=Mt-X-MP, where X is the second row length.
# If I,J,K are the total strip removals, the interval for y is
# [abs(Mp-J)-MP, min(M*d1, M*d2+K, M*d3-I)].
# At M=1 the lower endpoint lies in [-2,2] and each upper shift in [-2,2].
# Hence F(1)=3 requires all d_i >= -4 and min(d_i) <= 6.
# At every M the upper endpoint is then <=8M, so clipping each d_i at 10 is exact.
# For |p|>=3, a gap d_i+2|p| is >=2, enough for either strip's interlacing.
# The lower endpoint also stabilizes separately for p>=2 and p<=0.
sig = np.array([q for q in product(range(-3,4), range(3), *([range(-4,11)]*3))
                if min(q[2:]) <= 6], dtype=np.int64)
p,c,d1,d2,d3 = sig.T
keep = (d3+abs(p)-p >= 0) & (d2+abs(p)+p >= 0)
sig = sig[keep]

def count(sig, m):
    p,c,d1,d2,d3 = sig.T
    P = abs(p)
    g1, g2 = m*(d3+P-p), m*(d2+P+p)
    strips = [(i,j,m-i-j) for i in range(m+1) for j in range(m-i+1)]
    f = np.zeros(len(sig), dtype=np.int64)
    for i,j,k in strips:
        ok = (i<=g1) & (j<=g2) & (k<=m*c)
        for h,l,n in strips:
            I,J,K = i+h,j+l,k+n
            valid = ok & (I-j<=g1) & (J-k<=g2) & (K<=m*c)
            lo = abs(m*p-J)-m*P
            hi = np.minimum(np.minimum(m*d1,m*d2+K),m*d3-I)
            f += valid*np.maximum(0,hi-lo+1)
    return f

surv = sig[count(sig,1)==3]
seq = np.column_stack([count(surv,m) for m in range(6)])
print("relaxed signatures tested",len(sig),"survivors",len(surv))
print("relaxed histogram",sorted(Counter(map(tuple,seq.tolist())).items()))

# Lift clipped signatures into actual parameters. In a saturated class choose
# large representatives to satisfy the original t>s>=1 and r>=1 if possible.
p,c,d1,d2,d3 = surv.T
p = np.where(abs(p)==3,5*np.sign(p),p)
c = np.where(c==2,15,c)
d2 = np.where(d2==10,11,d2)
P = abs(p)
t = c+d2+P
s = c+d2-d1
a,b = t+d3+P,t+p
r = a+b+c-2*t-2
real = (t>s) & (s>=1) & (r>=1) & (a>=b) & (b>=c)
rows = np.column_stack((t,s,r,a,b,c))
lin = np.array([1,3,5,7,9,11])
tri = np.array([1,3,6,10,15,21])
print("realizable-survivor histogram",sorted(Counter(map(tuple,seq[real].tolist())).items()))
bad = np.flatnonzero(~((seq==lin).all(axis=1) | (seq==tri).all(axis=1)))
for i in bad[:12]:
    print("unexpected",surv[i].tolist(),"F",seq[i].tolist(),
          "physical",bool(real[i]),"lift",rows[i].tolist())
for f in (lin,tri):
    ids = np.flatnonzero(real & (seq==f).all(axis=1))
    if len(ids):
        i = min(ids,key=lambda i:(rows[i,0]+rows[i,2],tuple(rows[i])))
        print("example (t,s,r,a,b,c)",rows[i].tolist(),"F",seq[i].tolist())
```
