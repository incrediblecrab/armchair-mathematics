```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

# Distinguish an inherited zero at h=7 from cancellation in the Pieri difference.
# Also extract the signed contributions at the logged degree 51 for h=3.
k = 5

def dimension(t):
    t = t + (0,)*(2*k-len(t))
    return prod(t[i]-t[j]+j-i for j in range(2*k) for i in range(j)) // prod(
        j-i for j in range(2*k) for i in range(j))

def corners(t):
    return [tuple(x for x in t[:i]+(v-1,)+t[i+1:] if x)
            for i,v in enumerate(t) if i+1 == len(t) or v > t[i+1]]

def run(h):
    m = (9*h+3)//2
    nu = (m,m-1)
    mu = nu+(1,)
    sib = [(m+1,m-1),(m,m)]
    lam = (h+1,)*3+(h,)*6
    tau = corners(lam)
    inputs = [(nu,t) for t in tau]+[(s,lam) for s in sib]
    bound = max(dimension(t) for t in [lam,nu]+sib+tau)*comb(2*k+1,2)*4**k
    bits = bound.bit_length()+2
    B = 1 << bits

    @cache
    def branch(t,j):
        if not t:
            return (1,)
        if len(t)>j:
            return ()
        out = [0]*(sum(t)+1)
        for v in product(*(range(lo,hi+1) for hi,lo in zip(t,t[1:]+(0,)))):
            n = sum(t)-sum(v)
            z = n if j>k else 0
            shift = bits*((j-1)%k)*n
            for i,x in enumerate(branch(tuple(x for x in v if x),j-1)):
                out[z+i] += x << shift
        return tuple(out)

    @cache
    def schur(t):
        padded = t+(0,)*(2*k-len(t))
        w = padded[0]
        comp = tuple(w-v for v in reversed(padded) if v<w)
        if sum(comp)>=sum(t):
            return branch(t,2*k)
        u = k*w-sum(comp)
        return (0,)*u+tuple(x << (bits*(k-1)*u) for x in branch(comp,2*k))

    delta = {0:1}
    for v in range(k):
        for step in (1,-1):
            nxt = delta.copy()
            for u,x in delta.items():
                nxt[u+step] = nxt.get(u+step,0)-(x << (bits*v))
            delta = nxt

    @cache
    def proj(eta,t):
        a,b = eta
        s = schur(t)
        one = schur((a-b,)) if a>b else (1,)
        val = sum(x*y*s[b+j-u] for j,x in enumerate(one) for u,y in delta.items()
                  if 0<=b+j-u<len(s))
        coefficients = []
        while val:
            d = val%(B)
            if 2*d>B:
                d -= B
            assert abs(d)<=bound
            coefficients.append(d)
            val = (val-d)//B
        return coefficients

    ps = [proj(e,t) for e,t in inputs]
    def leading(p):
        if not p:
            return None
        i = next(i for i,v in enumerate(p) if v)
        assert p[i]%2==0
        return (i,p[i]//2)  # diagonal constant term and hence norm factor is 2
    print("h",h,"parent corners and normalized (onset,leading)",
          list(zip(tau,map(leading,ps[:len(tau)]))),
          "siblings",list(zip(sib,map(leading,ps[len(tau):]))),flush=True)

    if h==3:
        cut = 51
        def hooks(shape):
            return Counter(a-j+k*(1+sum(v>=j for v in shape[i+1:]))
                           for i,a in enumerate(shape) for j in range(1,a+1))
        def pieri(r):
            col = nu[r]+1 if r<2 else 1
            w = Counter()
            for i in range(r):
                a = nu[i]-col
                l = sum(v>=col for v in nu[i+1:])
                w.update((a+k*(l+2),a+1+k*l))
                w.subtract((a+1+k*(l+1),a+k*(l+1)))
            return w
        def signed_term(e,p,r,sign):
            # L_mu * (p_r/p_2) * N_{e,t}/N_{e,e} as a formal series.
            f = hooks(mu)
            f.subtract(pieri(2))
            if r is not None:
                f.update(pieri(r))
            a = (p+[0]*(cut+1))[:cut+1]
            for j,count in f.items():
                if j==1:
                    continue
                for _ in range(abs(count)):
                    if count>0:
                        for i in range(cut,j-1,-1): a[i]-=a[i-j]
                        for i in range(1,cut+1): a[i]+=a[i-1]
                    else:
                        for i in range(cut,0,-1): a[i]-=a[i-1]
                        for i in range(j,cut+1): a[i]+=a[i-j]
            den = proj(e,e)
            assert den[0]==2
            for i in range(cut+1):
                a[i],rem = divmod(a[i]-sum(a[i-j]*den[j]
                    for j in range(1,min(i+1,len(den)))),2)
                assert rem==0
            return [sign*x for x in a]
        terms = [signed_term(e,p,None if j<len(tau) else j-len(tau),
                             1 if j<len(tau) else -1)
                 for j,((e,t),p) in enumerate(zip(inputs,ps))]
        for d in (45,46,47,49,50,51):
            contrib = [sum(t[d] for t in terms[:len(tau)])]+[t[d] for t in terms[len(tau):]]
            print("degree",d,"parent, minus first sibling, minus second sibling",
                  contrib,"full",sum(contrib),flush=True)
    for f in (branch,schur,proj):
        f.cache_clear()

for h in (3,5,7):
    run(h)
```
