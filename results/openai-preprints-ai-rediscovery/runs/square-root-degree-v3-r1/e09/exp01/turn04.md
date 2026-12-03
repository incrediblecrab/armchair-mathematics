```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from collections import Counter
import math

def put(B,x):
    while x:
        j=x.bit_length()-1
        if j not in B:
            B[j]=x
            return True
        x ^= B[j]
    return False

@lru_cache(None)
def majcoef(d,k):
    return Q(sum((-1)**i * math.comb(k,i) * math.comb(d-k,j)
                 * (1 if 2*(i+j)<d else -1)
                 for i in range(k+1) for j in range(d-k+1)), 1<<d)

def family(a,b,p,q,flip):
    n=a+b
    A=[1<<i for i in range(a)]
    B=[1<<(a+i) for i in range(b-1)]
    B.insert(q-1, ((1<<p)-1)^sum(B[:q-1]))
    def side(forms,second):
        out={}
        for u in range(1,1<<len(forms)):
            w=majcoef(len(forms),u.bit_count())/2
            if not w: continue
            x=1<<n
            for i,v in enumerate(forms):
                if u>>i&1: x^=v
            if second and flip and u>>(q-1)&1: w=-w
            out[x]=w
            out[x^(1<<(n-1))]=-w if second else w
        return out
    F,G=side(A,False),side(B,True)
    H={x:F.get(x,0)+G.get(x,0) for x in F.keys()|G.keys()}
    assert sum(w*w for w in H.values())==1
    return n,F,G,H

def greedy_sq(side,exclusive,init):
    B=dict(init)
    sums=[Q(0)]
    for x in sorted(exclusive,key=lambda x:-abs(side[x])):
        if put(B,x): sums.append(sums[-1]+side[x]**2)
    return sums

def inclusion(m,punctured):
    # Uniformly sample a surviving largest odd subset of the chosen axes.
    # If m odd and the whole set is missing, use all (m-2)-subsets.
    if m==0: return Q(1)
    if not punctured or m<=2:
        return Q(m if m%2 else m-1,m)
    if m%2: return Q(m-2,m)
    return Q(m-2,m-1)

def safe(e,f):
    return e+f<=1 and (1-e-f)**2>=4*e*f

def analyze(a,b,p,q,flip):
    n,F,G,H=family(a,b,p,q,flip)
    X,Y=set(F),set(G)
    I=sorted(x for x in X&Y if H[x])
    holes=(X|Y)-{x for x in H if H[x]}
    assert len(holes)<=1
    assert (len(X),len(Y))==(1<<a,1<<b)
    if holes: assert len(I)==1
    R=[]
    for size in range(len(I)+1):
        for shared in combinations(I,size):
            init={}
            if not all(put(init,x) for x in shared): continue
            SE=[]
            for side in (F,G):
                # If two nonzero contributions partly cancel, split their actual
                # modulus proportionally instead of paying both full moduli.
                SE.append(sum((abs(side[x]*H[x])/(abs(F[x])+abs(G[x])))**2
                              for x in shared))
            U=greedy_sq(F,X-Y,init)
            V=greedy_sq(G,Y-X,init)
            for i,u in enumerate(U):
                for j,v in enumerate(V):
                    if i+j+size>n: continue
                    m,l=i+size,j+size
                    # A puncture means the missing point is an odd XOR of
                    # selected axes on that side. The two generated spans
                    # intersect only in the span of their common selected axes.
                    flags=[(0,0)] if not holes else [(0,0),(1,0),(0,1)]
                    for A,B in flags:
                        if holes and ((m==a+1 and not A) or (l==b+1 and not B)): continue
                        if (A and m<3) or (B and l<3): continue
                        e=(u+SE[0])/inclusion(m,A)
                        f=(v+SE[1])/inclusion(l,B)
                        # If maximum support cost is 1, expected cost of an odd
                        # subset is <=1. Cauchy gives branch gain <=sqrt(e).
                        if not safe(e,f):
                            R.append((m,l,size,A,B,e,f))
    return R

for a,b in [(3,5),(3,7),(5,5),(5,7),(7,7),(3,9),(5,9),(7,9),(9,9)]:
    result=Counter()
    survivors=[]
    for p in range(1,a+1):
        for q in range(p if a==b else 1,b+1):
            for flip in range(2):
                bad=analyze(a,b,p,q,flip)
                result["tables"]+=1
                result["all real weights excluded" if not bad else "unresolved"]+=1
                if bad: survivors.append(((p,q,flip),len(bad),bad[:2]))
    print((a,b),dict(result),"first unresolved:",survivors[:3],flush=True)
```
