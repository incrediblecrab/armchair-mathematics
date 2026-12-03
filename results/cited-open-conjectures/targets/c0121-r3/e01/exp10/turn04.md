```python
from math import comb, factorial
from fractions import Fraction

# Isolate the part of the full summand that does not already consist of
# reciprocal factorials of affine forms. Can it certify the whole x6 slice,
# term by term, by two applications of the paper's midpoint inequality?
#
# Full summand = a! b! c! G(t,i,j) divided by the factorials of
# a-t-U-L, c-t-W-R, t+L+i, t+R+j, b-t-i-j.
# Round i and j oppositely: this balances i+j as well as each index.
def test(U,W,ts):
    K = max(ts)+1+U+W
    facts = [factorial(k) for k in range(K+1)]
    def table(t):
        return {(i,j):comb(t+W+i,i)*comb(t+U+j,j)
                      * (facts[U]//facts[U-i])*(facts[W]//facts[W-j])
                      * (facts[K]//facts[t+i+j])
                for i in range(U+1) for j in range(W+1)
                if min(t+W,t+U,t+i+j)>=0}
    count = failures = 0
    worst = None
    for t in ts:
        A,B,D = (table(t+k) for k in (-1,0,1))
        mids = {(s,v): B.get((s//2,(v+1)//2),0)*B.get(((s+1)//2,v//2),0)
                for s in range(2*U+1) for v in range(2*W+1)}
        for (i,j),a in A.items():
            for (k,l),d in D.items():
                n,den = mids[i+k,j+l],a*d
                count += 1
                if n<den:
                    failures += 1
                    if worst is None or n*worst[1]<den*worst[0]:
                        worst = (n,den,(U,W,t,i,j,k,l))
    return count,failures,worst

for size in range(9):
    ct = fl = 0
    ex = None
    for u in range(size+1):
        for v in [size]:
            n,f,e = test(u,v,[*range(1-u,13),24,64,200])
            ct += n
            fl += f
            if e and (ex is None or e[0]*ex[1]<e[1]*ex[0]):
                ex = e
    print("max(U,W), midpoint pairs, failures, worst (ratio, U W t i- j- i+ j+):",
          size,ct,fl,(Fraction(ex[0],ex[1]),ex[2]) if ex else None,flush=True)
```
