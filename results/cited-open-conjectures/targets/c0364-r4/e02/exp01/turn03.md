```python
from collections import Counter
from itertools import combinations, product
from sympy import Matrix, expand, symbols

# The ground arrays are bounded 3-by-4 transportation tables with cell
# (w,4) forbidden. Check every possible basis, independently of the margins.
edges = [(i,j) for i in range(3) for j in range(4) if (i,j) != (0,3)]
B = Matrix(6,len(edges),lambda v,e:
           int(v == edges[e][0]) - int(v == 3 + edges[e][1]))
dets = Counter(abs(int(B[:,list(J)].det())) for J in combinations(range(len(edges)),6))
assert set(dets) == {0,1}
print("Absolute transportation basis determinants:", dict(dets))

# Certify the exact real maximum roof, not just its floor.
# At height h, the three w intervals are [max(h,L), min(a,r-h)],
# [h,min(b,r-h)], [h,min(c,r-h)], and their sum must equal r+s.
A = symbols("a b c")
r,s,L,h = symbols("r s L h")
W = r+s
s0, gap = s-h, r-s-h
certs = []
def identity(slack,*nonnegative_terms):
    assert expand(slack-sum(nonnegative_terms)) == 0
    certs.append(slack)

# Candidate height bound: min(s,r-s,a,b,c,r-L,a+b-s,a+c-s,b+c-s).
# All its terms bound any feasible h. Conversely, below this bound
# all interval and sum tests have the following nonnegative certificates.
for ai in A:
    identity(ai-h,ai-h)
    identity(r-2*h,s0,gap)
identity(A[0]-L,A[0]-L)  # L=max(0,o-p) <= a
identity(r-h-L,r-L-h)
identity(W-3*h,2*s0,gap)
identity(W-L-2*h,r-L-h,s0)
for mask in product((False,True),repeat=3):
    left = [ai for ai,use_r in zip(A,mask) if not use_r]
    n = sum(mask)
    slack = sum(left) + n*(r-h) - W
    if n == 0:
        identity(slack,sum(A)-W)  # equals p+q
    elif n == 1:
        identity(slack,sum(left)-s-h)
    elif n == 2:
        identity(slack,left[0]-h,gap)
    else:
        identity(slack,s0,2*gap)
print("Symbolically verified interval/sum slack identities:",len(certs))

def tails(S):
    for a in range(1,S-1):
        for b in range(1,S-a):
            for o in range(a+1):
                for p in range(S+1):
                    for q in range(min(p,S-p)+1):
                        for r in range((S-p-q+1)//2,S-p-q+1):
                            yield (a,b,S-a-b,o,p,q,r,S-p-q-r)

def box_points(A,lo,hi,total):
    for x in range(max(lo[0],total-hi[1]-hi[2]), min(hi[0],total-lo[1]-lo[2])+1):
        for y in range(max(lo[1],total-x-hi[2]), min(hi[1],total-x-lo[2])+1):
            yield x,y,total-x-y

def projected(X):
    a,b,c,o,p,q,r,s=X
    A=(a,b,c)
    L=max(0,o-p)
    U=tuple(min(ai,r) for ai in A)
    F=min(s,r-s,*A,r-L,a+b-s,a+c-s,b+c-s)
    pts=list(box_points(A,(L,0,0),U,r+s))
    if not pts:
        assert F<0
        return [],F
    roofs=[min(s,r-s,*w,*(r-z for z in w)) for w in pts]
    assert max(roofs)==F
    if F>0 and len(pts)>1:
        # A non-point slice with positive roof has dimension two:
        # if its first interval had zero width, either L=r (zero roof),
        # or L=a>0 forces o=a,p=q=0 and w=(a,b,c).
        assert L<U[0] and 0<U[1] and 0<U[2]
        assert L<r+s<sum(U) and len(pts)>=3
    return list(zip(pts,roofs)),F

stats=Counter()
for S in range(3,13):
    for X in tails(S):
        pts,F=projected(X)
        stats["tested"]+=1
        if F>0:
            stats["positive roof, singleton projection" if len(pts)==1 else
                  "positive roof, at least three projected points"]+=1
print("Integer roof/projection checks:",dict(stats))

def exact(X,M):
    a,b,c,o,p,q,r,s=Y=tuple(M*z for z in X)
    pts,F=projected(Y)
    ground=weighted=0
    for w,f in pts:
        lo=(max(0,o-w[0]),0,0)
        hi=tuple(ai-z for ai,z in zip((a,b,c),w))
        n=sum(1 for total in range(q,p+1) for _ in box_points((a,b,c),lo,hi,total))
        assert n>0
        ground+=n
        weighted+=n*(1+f)
    return ground,F,weighted

for X in [(2,2,2,2,0,0,4,2),(1,1,1,1,2,1,0,0),(1,1,1,1,1,1,1,0)]:
    print("X",X,"(ground, maximum roof, LR) for M=1..6:",
          [exact(X,M) for M in range(1,7)])
```
