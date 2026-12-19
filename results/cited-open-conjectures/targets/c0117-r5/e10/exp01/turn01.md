```python
from math import comb, factorial

# F_k(t) = sum_s U_k(s) t^s/(s!)^2, t=xy in the two-variable
# Gessel determinant. Its bordering-minor identity is
# F_{k+1} F_{k-1} = F_k (t F_k'' + F_k') - t (F_k')^2.
# Pairing terms i and s+1-i on the right gives squared binomial differences.
K, limit = 11, 800
U = [[1] + [0]*(limit+K), [1]*(limit+K+1)]
for k in range(1, K):
    prev, cur = U[k-1], U[k]
    nxt = []
    c = [1]
    for s in range(limit+K-k+1):
        right = cur[s+1] + sum(
            (c[i]-c[i-1])**2 * (cur[i]*cur[s+1-i])
            for i in range(1, s//2+1)
        )
        left_rest = sum(c[i]**2 * (prev[i]*nxt[s-i])
                        for i in range(1, s+1)) if k > 1 else 0
        nxt.append(right-left_rest)
        c = [1] + [a+b for a,b in zip(c,c[1:])] + [1]
    U.append(nxt)
    assert all(nxt[s] == factorial(s) for s in range(k+2))
assert all(U[2][s] == comb(2*s,s)//(s+1) for s in range(limit+1))

# Independent small-index check using the Young-tableau branching rule and RSK.
shapes = {(): 1}
for s in range(33):
    exact = [0]*(s+1)
    for p,f in shapes.items():
        exact[p[0] if p else 0] += f*f
    assert all(U[k][s] == sum(exact[:k+1]) for k in range(1,K+1))
    ns = {}
    for p,f in shapes.items():
        for i in range(len(p)+1):
            if i == len(p):
                q = p+(1,)
            elif i == 0 or p[i-1] > p[i]:
                q = p[:i]+(p[i]+1,)+p[i+1:]
            else:
                continue
            ns[q] = ns.get(q,0)+f
    shapes = ns

def minor(a,s):
    return a[s]*a[s+2] - a[s+1]**2

threshold = {1: 0}
print("k N last_negative strict_from floor(1000H/X) floor(1000Hnext/H) b")
for k in range(2,K+1):
    u,v = U[k],U[k-1]
    w = [a-b for a,b in zip(u,v)]
    b = k*k*(k-1)**2
    neg, nonpos = [], []
    for s in range(limit+1-3):
        h, hw = minor(u,s), minor(w,s)
        x = h + minor(v,s) - hw
        if hw < 0:
            neg.append(s)
        if hw <= 0:
            nonpos.append(s)
        if h > x > 0 and minor(u,s+1) > b*h:
            t = max(nonpos,default=-1)+1
            threshold[k] = t
            print(k,s,max(neg,default=None),t,1000*h//x,
                  1000*minor(u,s+1)//h,b,flush=True)
            if k >= 6:
                print("  H(w) at s=t-1,t:",minor(w,t-1),minor(w,t))
            break
    else:
        print(k,"no anchor through",s,flush=True)

if len(threshold) == K:
    M = {d: 1+max(threshold[k] for k in range(1,d)) for d in range(3,13)}
    print("minimum m for tail interpolation by degree:",M)
    tails = [(22,7,177424),(22,8,127511),(23,7,364082),
             (23,8,263237),(23,9,162393)]
    print("uncovered listed tails (m,d,n_lo,n_hi):",
          [(m,d,116992,end) for m,d,end in tails if m<M[d]])
```
