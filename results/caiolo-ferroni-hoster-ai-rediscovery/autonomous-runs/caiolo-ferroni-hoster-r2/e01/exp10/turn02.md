```python
from functools import cache
from itertools import product
from math import comb, prod

# Clear the Gaussian denominators and certify signs for unbounded dimensions.
# X=q^m, T=q^(n-m), so q^n=X*T (assume m<=n by symmetry).
types = sorted((t for t in product(range(3), range(6), range(6))
                if 1 <= sum(t) <= 5), key=sum)
children = {t: [u for u in types if u != t and all(x <= y for x,y in zip(u,t))]
            for t in types}
stable = [u for u in range(16) if not (u & (u << 1))]
wt = [[sum((-1)**((31^u).bit_count()-mask.bit_count()) for u in stable
           if u.bit_count() == h and not (mask & u)) for mask in range(32)]
      for h in range(3)]

@cache
def discriminant(q):
    @cache
    def G(n,k):
        if k == 0 or k == n:
            return 1
        return G(n-1,k) + q**(n-k)*G(n-1,k-1)
    B = [prod(q**i-q**j for j in range(i)) for i in range(6)]
    basis = [[1]]
    for j in range(5):
        old = basis[-1]
        basis.append([a-q**j*b for a,b in zip([0]+old,old+[0])])
    gs = [{(0,0): B[5]*w[0]} for w in wt]
    flags = {}
    for t in types:
        d,a,b = t
        bit = 1 << (sum(t)-1)
        f = [1] + [0]*(bit-1)
        for u in children[t]:
            c,i,j = u
            w = G(d,c)*G(a,i)*G(b,j)*q**((d-c)*(i+j))
            k = 1 << (sum(u)-1)
            for mask,v in enumerate(flags[u]):
                f[k|mask] += w*v
        flags[t] = f
        scale, rem = divmod(B[5], B[a]*B[b])
        assert rem == 0
        scale *= G(2,d)*q**((2-d)*(a+b))
        for g,w in zip(gs,wt):
            z = scale*sum(v*w[bit|mask] for mask,v in enumerate(f))
            for i,xi in enumerate(basis[a]):
                for j,yj in enumerate(basis[b]):
                    key = (i+j,j)
                    g[key] = g.get(key,0) + z*xi*yj
    if q == 2:
        assert [sum(c*4**i*2**j for (i,j),c in g.items()) for g in gs] == [
            v*B[5] for v in (43008,512824,515554)]
    D = {}
    for g,h,w in [(gs[1],gs[1],1),(gs[0],gs[2],-4)]:
        for (i,j),a in g.items():
            for (k,l),b in h.items():
                key = (i+k,j+l)
                D[key] = D.get(key,0) + w*a*b
    return D

def shift(i,x,variable):
    return [comb(i,j)*x**(i-j) for j in range(i+1)] if variable else [x**i]

# A chart fixes m or uses X=q^m0+u. Independently, it fixes the gap
# or uses T=q^k0+v. All remaining u,v are nonnegative.
def chart(q,m,k,mvar,kvar):
    D = discriminant(q)
    xs = [shift(i,q**m,mvar) for i in range(11)]
    ts = [shift(j,q**k,kvar) for j in range(11)]
    tmp = {}
    for (i,j),c in D.items():
        for l,b in enumerate(ts[j]):
            tmp[i,l] = tmp.get((i,l),0) + c*b
    row = {}
    for (i,l),c in tmp.items():
        for h,a in enumerate(xs[i]):
            row[h,l] = row.get((h,l),0) + c*a
    return row

samples = (2,3,7,31,257)
@cache
def passes(m,k,mvar,kvar):
    return all(min(chart(q,m,k,mvar,kvar).values()) >= 0 for q in samples)

def choose_charts():
    for M in range(4,13):
        charts = []
        for m in range(2,M+1):
            mv = (m == M)
            for k in range(21):
                if passes(m,k,mv,True):
                    charts.append((m,k,mv,True))
                    break
                if not passes(m,k,mv,False):
                    break
                charts.append((m,k,mv,False))
            if not charts or charts[-1][0] != m or not charts[-1][3]:
                break
        else:
            return M,charts
    return None

result = choose_charts()
if result is None:
    print("Simple charts failed. At m>=4, gap k fixed or variable, minimum signs:")
    for k in range(16):
        for kv in (False,True):
            print(k,kv,[(q,min(chart(q,4,k,True,kv),
                                 key=chart(q,4,k,True,kv).get))
                        for q in samples if min(chart(q,4,k,True,kv).values()) < 0])
else:
    M,charts = result
    K = max(c[1] for c in charts)
    print("Charts (m threshold, gap threshold, m variable, gap variable):",charts,flush=True)
    # Each cleared gamma coefficient has q-degree <=56 before substituting
    # X,T: B5 contributes <=25, the Gaussian for shared dimension <=1,
    # graph lifts <=10, internal flags <=10 and the two Newton bases <=10.
    # The discriminant has degree <=10 in each of X,T.
    degree = 112+10*(M+K)
    print("Uniform degree bound in q:",degree,flush=True)
    @cache
    def entries(q):
        return tuple(v for c in charts for _,v in sorted(chart(q,*c).items()))
    def certify(base):
        rows = [entries(q) for q in range(base,base+degree+1)]
        for order in range(degree+1):
            if min(rows[0]) < 0:
                return False,(order, next(i for i,v in enumerate(rows[0]) if v<0))
            rows = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(rows,rows[1:])]
        return True,None
    for base in (2,4,8,16):
        if any(min(entries(q)) < 0 for q in range(2,base)):
            print("A chart has a negative monomial coefficient at a small integer q.")
            break
        ok,detail = certify(base)
        print("Newton basis binom(q-%d,j):"%base,ok,detail,flush=True)
        if ok:
            constants = [chart(2,*c)[0,0] for c in charts]
            print("All",len(entries(base)),"chart coefficients certified nonnegative;",
                  "all chart constants positive at base:",
                  all(chart(base,*c)[0,0]>0 for c in charts))
            print("At q=2 minimum cleared chart constant:",min(constants))
            print("All integer q>=2 and all dimensions m,n>=2 covered.")
            break
```
