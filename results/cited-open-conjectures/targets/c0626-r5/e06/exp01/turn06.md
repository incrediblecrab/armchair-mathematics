```python
from itertools import product
from math import comb, prod

# Realize the obstruction in six explicit two-label fibers, distinct even
# after reducing their quotient labels modulo 2.
O = (0,)*5
E = [tuple(int(i == j) for j in range(5)) for i in range(5)]
A = [O, *E, *[tuple(E[3][j]+E[4][j]-E[i][j] for j in range(5)) for i in range(3)]]
L = [tuple(v[j]-E[2][j] for j in range(5)) for v in (E[3], E[4], A[8])]
labels = A+L
M = (38,)+(63,)*8+(31,)*3
C = tuple(m//8 for m in M)
assert sum(M)==635 and C==(4,)+(7,)*8+(3,)*3
fibers = {}
for i,(a,b,c,d,e) in enumerate(labels):
    fibers.setdefault(((a+b)%64,d%64,e%64),[]).append(i)
assert len(fibers)==6 and all(len(f)==2 for f in fibers.values())
assert len({tuple(x%2 for x in v) for v in fibers})==6
print("heavy, light:",A,L)
print("fibers of (x1+x2,x4,x5) mod 64, zero-based type indices:",fibers)

def solve(K,q,cap,active):
    total, witness = 0,None
    for ns in product(*(range(cap[i]+1) for i in active)):
        x = tuple((-sum(n*labels[i][j] for n,i in zip(ns,active)))%q for j in range(5))
        x0 = K-sum(x)-sum(ns)
        if not (0<=x0<=cap[0] and all(x[j]<=cap[j+1] for j in range(5))):
            continue
        cnt = [x0,*x]+[0]*6
        for i,n in zip(active,ns):
            cnt[i]=n
        assert sum(cnt)==K and all(sum(k*p[j] for k,p in zip(cnt,labels))%q==0 for j in range(5))
        if witness is None:
            witness=tuple(cnt)
        total+=prod(comb(c,k) for c,k in zip(cap,cnt))
    return total,witness

for i in range(9,12):
    ans = tuple(solve(K,8,C,(6,7,8,i))[0] for K in (8,40))
    assert ans==(0,0)
    print("single-light indexed packet (N8,N40):",L[i-9],ans)
for K in (8,40):
    n,w=solve(K,8,C,tuple(range(6,12)))
    print("all lights, indexed packet count and witness:",K,n,w)
    if K==40 and w:
        print("corresponding 320 original term counts:",tuple(8*k for k in w))

# Explain the large survivor count independently of subset-sum DP.
# All eight nonzero heavy labels have coordinate sum 1. Without the zero
# label, their zero sums have x_i=y_i (i=1,2,3), x4=x5=(-sum y_i)%8.
lengths = {2*sum(y)+2*((-sum(y))%8) for y in product(range(8),repeat=3)}
zero_layer = sum(sum(v)%8==0 for v in product(range(8),repeat=5))
assert not lengths.intersection({8,40}) and zero_layer==4096
print("lengths without the zero heavy or lights:",sorted(lengths))
print("coordinate-sum-zero light labels all excluded from a one-light witness:",zero_layer)
```
