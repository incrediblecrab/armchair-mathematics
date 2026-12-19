```python
from fractions import Fraction
from itertools import product
from math import comb, factorial
from functools import lru_cache

def det(M):
    A = [row[:] for row in M]
    sign = prev = 1
    for i in range(len(A)-1):
        if not A[i][i]:
            p = next((p for p in range(i+1,len(A)) if A[p][i]), None)
            if p is None:
                return 0
            A[p], A[i] = A[i], A[p]
            sign = -sign
        pivot = A[i][i]
        for j in range(i+1,len(A)):
            q = A[j][i]
            for k in range(i+1,len(A)):
                A[j][k] = (pivot*A[j][k] - q*A[i][k])//prev
        prev = pivot
    return sign*A[-1][-1]

@lru_cache(None)
def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def newton_counts(values):
    C = []
    while values:
        C.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return C

@lru_cache(None)
def basis(d):
    f = [1]
    columns = []
    for k in range(d+1):
        columns.append([x*(factorial(d)//factorial(k)) for x in f])
        f = [b-k*a for a,b in zip(f+[0],[0]+f)]
    return columns

def coefficients(values):
    C = newton_counts(values)
    d = len(C)-1
    nums = [0]*(d+1)
    for count,col in zip(C,basis(d)):
        for j,x in enumerate(col):
            nums[j] += count*x
    assert C[0] == 0 and C[1] == 1 and C[-1] > 0
    assert sum(nums) == factorial(d)
    return C, nums, factorial(d)

def one_cell(h,w,drops):
    starts = [h]
    for g in reversed(drops):
        starts.append(starts[-1]+g)
    starts.reverse()
    ends = [c+w-1 for c in starts]
    d = h*w+1
    # Conditional on the value p (labels 1..t) immediately above the
    # attachment, the southwest band cell has p choices, and the attachment
    # t+1-p. Extending the band one step left instead gives binom(p+1,2).
    # Thus F=(t+2)F_A-2F_B, B the extended ordinary skew shape.
    delta = [[v-c+1 for c in starts] for v in ends]
    vals = [0]
    for t in range(1,d+1):
        M = [[choose(t-1+n,n+j-i) for j,n in enumerate(row)]
             for i,row in enumerate(delta)]
        a = det(M)
        for i,row in enumerate(delta):
            n = row[-1]+1
            M[i][-1] = choose(t-1+n,n+h-1-i)
        vals.append((t+2)*a-2*det(M))
    C,nums,den = coefficients(vals)
    W = ends[0]-h+1
    linear = Fraction(2*factorial(h)*factorial(W-1),factorial(h+W))
    assert linear == Fraction(nums[1],den), (h,w,drops,linear,nums[1],den)
    lam = tuple(v-i+1 for i,v in enumerate(ends,1))+(1,)
    mu = tuple(c-i for i,c in enumerate(starts,1) if c>i)
    if min(nums[1:]) <= 0:
        print("nonpositive",lam,mu,[(j,Fraction(n,den)) for j,n in enumerate(nums) if j and n<=0],"strict chains",C,flush=True)
    return linear, sum(x>0 for x in nums),lam,mu,vals[2]

for h in (5,6,7):
    for w in (4,5):
        cases = [(one_cell(h,w,gaps),gaps)
                 for gaps in product(range(1,w-1),repeat=h-1)
                 if 1 in gaps and w-2 in gaps]
        (m,_,lam,mu,f2),g = min(cases)
        print("h,w",h,w,"shapes",len(cases),"binary-drop subset",
              sum(set(gaps)=={1,w-2} for _,gaps in cases),
              "positive coefficients",sum(data[1] for data,_ in cases),
              "distinct linear terms",len({data[0] for data,_ in cases}),
              "min",m,"max",max(data[0] for data,_ in cases),
              "min example",lam,mu,"drops",g,"F(2)",f2,flush=True)
```
