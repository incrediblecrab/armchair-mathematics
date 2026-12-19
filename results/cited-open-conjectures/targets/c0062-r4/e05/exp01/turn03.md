```python
from itertools import product, accumulate
from math import comb
from time import monotonic

def binary_numerators(r):
    n, A, S = 6*r, 4*r, 3*r-1
    heights = (3*r, 2*r, r)
    # The binary monomial coefficients M_i have l1 norm binom(n,i).
    # The inverse of [n-2j choose i-j]_t is (7.2) of the paper:
    # its (s,i) entry has constant sign, with absolute value at 1
    # binom(N,h)+binom(N-1,h-1), N=n-s-i, h=s-i.
    bound = max(sum(comb(n,i)*(comb(n-s-i,s-i) +
                      (comb(n-s-i-1,s-i-1) if i<s else 0))
                    for i in range(s+1)) for s in range(S+1))
    width = (bound.bit_length()+1+7)//8
    bits, stride = 8*width, 8*width*(A+1)
    # Pack q in the fast coordinate, t in the slow one. No bivariate
    # aliasing: every HHL summand has q-degree at most A. By induction
    # in the triangular solve deg_t C_i <= n(lambda)+i(n-i).
    D = 1+sum(comb(h,2) for h in heights)+n*n//4
    L = stride*D
    mask = (1 << L)-1
    words = {h:list(product(range(2),repeat=h)) for h in (1,2,3)}
    rows = [1]*r+[2]*r+[3]*r
    dp = {u:[int(i==sum(u)) for i in range(S+1)] for u in words[1]}
    levels = [1,0,0]
    for h,l in zip(rows,rows[1:]):
        nd = {v:[0]*(S+1) for v in words[l]}
        for u,src in dp.items():
            for v,dst in nd.items():
                # inv triple for upper cells i<j and lower cell i;
                # the leg+1 of an upper descent is levels[i].
                inv = sum((u[i]>u[j])+(u[j]>v[i])-(u[i]>v[i])
                          for j in range(h) for i in range(j))
                maj = sum(levels[i] for i in range(h) if u[i]>v[i])
                assert 0 <= inv <= comb(h,2)
                sh = (comb(h,2)-inv)*bits+maj*stride
                add = sum(v)
                for i in range(S+1-add):
                    if src[i]:
                        dst[i+add] += src[i] << sh
        dp = nd
        for j in range(l):
            levels[j] += 1
    M = [0]*(S+1)
    for u,src in dp.items():
        inv = sum(u[i]>u[j] for j in range(3) for i in range(j))
        for i,v in enumerate(src):
            M[i] += v << ((3-inv)*bits)
    assert M[0] == 1 << (A*bits)
    # omega J_lambda[X/(1-t)] = q^A Htilde_lambda[X;1/q,t].
    # Binary specialization keeps exactly the conjugates (n-s,s).
    # M_i = sum_j C_j [n-2j choose i-j]_t with F_j=b_mu(t) C_j.
    # Update C_j times successive Gaussians using just two factors.
    ans = []
    for j in range(S+1):
        packed = M[j] & mask
        tmp = packed
        for h in range(1,S-j+1):
            tmp = (tmp-(tmp << ((n-2*j-h+1)*stride))) & mask
            shift = h*stride
            while shift < L:
                tmp = (tmp+(tmp << shift)) & mask
                shift *= 2
            M[j+h] = (M[j+h]-tmp) & mask
        raw = packed.to_bytes(L//8,"little")
        f = {}
        carry = 0
        for idx in range((A+1)*D):
            v = int.from_bytes(raw[idx*width:(idx+1)*width],"little")+carry
            carry = int(v >= (1 << (bits-1)))
            v -= carry << bits
            if v:
                b,a = divmod(idx,A+1)
                f[a,b] = v
        ans.append(f)
    assert ans[0] == {(A,0):1}
    return ans

def specialize(f,k,m):
    p = [0]*(1+max(a*k+b for a,b in f))
    for (a,b),v in f.items():
        p[a*k+b] += v
    for _ in range(m):
        p = list(accumulate(p))
        assert not p.pop()
    return p

def full(p,n,s):
    for j in (*range(1,s+1), *range(1,n-2*s+1)):
        z = list(accumulate(p+[0]*(j-1)))
        p = [v-(z[i-j] if i>=j else 0) for i,v in enumerate(z)]
    return p

def edge(p):
    lo = next(i for i,v in enumerate(p) if v)
    hi = len(p)-1-next(i for i,v in enumerate(reversed(p)) if v)
    return (lo,hi,p[lo:lo+3],p[hi-2:hi+1],p[(lo+hi)//2],p[lo:hi+1].count(0))

def newton(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

def certify(r,s,f):
    m = s
    shift = min(a for a,b in f)
    f = {(a-shift,b):v for (a,b),v in f.items()}
    A = max(a for a,b in f)
    B = max(b for a,b in f)
    K = B+1
    H = {}
    cnt = 0
    for k in range(1,K+m):
        p = specialize(f,k,m)
        if min(p)<0:
            h = full(p,6*r,s)
            d = next((d for d,v in enumerate(h) if v<0),None)
            if d is not None:
                raise ValueError("negative FULL coefficient",(r,s,k,d+shift*k,h[d]))
            raise ValueError("reduced negativity ONLY",(r,s,k))
        if k<K:
            cnt += len(p)
        else:
            H[k] = p+[0]*(A*k+B+1-len(p))
    for a in range(A+1):
        for u in range(B+1):
            assert min(newton([H[k][a*k+u] for k in range(K,K+m)]))>=0, (
                "inconclusive reduced line",r,s,a,u)
    for a in range(A):
        g = [[H[K+x+y][a*(K+x+y)+B+x] for y in range(m-x)] for x in range(m)]
        while g:
            assert min(newton(g[0]))>=0, ("inconclusive reduced gap",r,s,a)
            g = [[v-u for u,v in zip(row,nxt)] for row,nxt in zip(g,g[1:])]
    return cnt,(A+1)*(B+1),A

start = monotonic()
for r in (6,7,8):
    fs = binary_numerators(r)
    print("binary HHL complete",r,"seconds",round(monotonic()-start,2),flush=True)
    s = 3*r-1
    for k in (2,2*r+1):
        e = edge(full(specialize(fs[s],k,s),6*r,s))
        print("full (r,s,k), lo hi first3 last3 middle holes",(r,s,k),e,flush=True)
        if (r,k)==(6,13):
            assert e == (78,619,[1,35,627],[628,35,1],
                         98353735838190503526600806334005655,0)
    if r==6:
        continue
    stats = [0,0,0]
    for s,f in enumerate(fs[1:],1):
        res = certify(r,s,f)
        stats = [x+y for x,y in zip(stats,res)]
    print("ALL k certified",r,"targets",len(fs)-1,
          "reduced finite entries, lines, gaps",stats,
          "seconds",round(monotonic()-start,2),flush=True)
```
