```python
from itertools import accumulate, product
from math import comb

# Test whether the first 12 gamma coefficients can be certified for ALL n,
# not just the n for which the entire gamma vector was scanned.
K, M, S = 12, 60, 1000
def ceildiv(x,y): return (x+y-1)//y

def hex_data(k):
    states = [(a,b,k-a-b) for a in range(k+1) for b in range(k-a+1)]
    # For the K_3,3-minus-diagonal layer, the interval length is 1 plus
    # min of the nine upper-minus-lower endpoint differences.
    T = [[1+min(k-max(a),k-max(b),*(x+y for x,y in zip(a,b)))
          for b in states] for a in states]
    v = [1]*len(T)
    L = [sum(v)]
    for n in range(1,M+2):
        w = [sum(x*y for x,y in zip(row,v)) for row in T]
        if n == M+1:
            lo = min(S*y//x for x,y in zip(v,w))
            hi = max(ceildiv(S*y,x) for x,y in zip(v,w))
        v = w
        L.append(sum(v))
    # lo*v_M <= S*T*v_M <= hi*v_M persists under multiplication by T.
    return L,lo,hi

def four_data(k):
    L = [0]*(M+1)
    hi = 0
    for p in range(-2*k,k+1):
        states = [(a,c) for a,c in product(range(k+1),repeat=2)
                  if 0 <= a-c-p <= k]
        m = len(states)
        by_a = [[] for _ in range(k+1)]
        by_c = [[] for _ in range(k+1)]
        for i,(a,c) in enumerate(states):
            by_a[a].append((i,c))
            by_c[c].append((i,k-a+1))
        def step(v):
            out, cols = [0]*m, [0]*(k+1)
            for c in range(k,-1,-1):
                for i,j in by_a[k-c]:
                    cols[j] += v[i]
                if by_c[c]:
                    prefix = list(accumulate(cols,initial=0))
                    low = max(0,-p-c)
                    if low <= k:
                        base = prefix[low]
                        for i,end in by_c[c]:
                            if end > low:
                                out[i] = prefix[end]-base
            return out
        v = step([1]*m)
        degree = max(v)
        if not degree:
            continue
        for _ in range(23):
            v = step(v)
        w = step(step(v))
        assert all(x or not y for x,y in zip(v,w))
        hi = max(hi,max(ceildiv(S*y,x) for x,y in zip(v,w) if x))
        # T is symmetric. Each sector's T^2 has spectral radius <= hi/S
        # on deleting its isolated states, by the positive test vector v.
        bits = (degree**(2*M)).bit_length()
        mask = (1<<bits)-1
        shifts = [i*bits for i in range(m)]
        z = [1<<j for j in shifts]
        for n in range(1,M+1):
            z = step(step(z))
            L[n] += sum((row>>j)&mask for row,j in zip(z,shifts))
    # L(n) is a power sum of nonnegative eigenvalues, hence log-convex.
    lo = S*L[M]//L[M-1]
    return L,lo,hi

for kind,fn,start,dim in [('hex',hex_data,1,lambda n:3*n+2),
                           ('four',four_data,2,lambda n:4*n+1)]:
    data = [fn(k) for k in range(K+1)]
    L = [x[0] for x in data]
    assert [row[2] for row in L[:5]] == (
        [1,27,300,1974,9201] if kind=='hex' else [1,41,606,4986,27951])
    bad, zeros, checked = [], [], 0
    for n in range(start,M+1):
        d,s = dim(n),dim(n)-2
        g = []
        for i in range(min(K,s//2)+1):
            h = sum((-1)**j*comb(d+1,j)*L[i-j][n] for j in range(i+1))
            g.append(h-sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)))
            if i>=2: checked += 1
            if g[-1]<0: bad.append((n,i,g[-1]))
            if not g[-1]: zeros.append((n,i))
    print(kind,"finite higher checks",checked,"negative",bad,"zeros",zeros,flush=True)
    # B=2(2d-1). Certify L_i(n)/L_{i-1}(n) >= B(n) for n>=M
    # by comparing its lower growth factor lo_i/hi_{i-1} with B(n+1)/B(n).
    B = lambda n: 2*(2*dim(n)-1)
    base = min((L[i][M]//L[i-1][M],i) for i in range(1,K+1))
    growth = min((S*data[i][1]//data[i-1][2],i) for i in range(1,K+1))
    print(kind,"min floor adjacent L ratio at M",base,"required",B(M),
          "min floor 1000*growth bound",growth,
          "required",ceildiv(S*B(M+1),B(M)),flush=True)
    assert base[0]>=B(M) and growth[0]*B(M)>=S*B(M+1)
    # In L_i=sum_j A_ij gamma_j, A_ii=1 and for r=i-j>0:
    # A_ij=[t^r](1+t)^(s-2j)/(1-t)^(d+1) <= (2d-1)^r.
    # Inducting with 0<=gamma_j<=L_j bounds the entire off-diagonal
    # contribution by L_i * sum_{r=1}^i 2^-r < L_i.
    print(kind,"uniform strictly positive tail certified, indices 1..",K,
          "all n >=",M,flush=True)
```
