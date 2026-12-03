```python
from functools import lru_cache
from math import comb, factorial
from time import monotonic

# Keep all jet monomials having at most one index > cap. The discarded
# monomials form an ideal stable under differentiation. This tests *all*
# tuples with m bounded degrees and one unrestricted degree simultaneously.
def test(p, Q, cap, seconds):
    start = monotonic()
    s = (p-1)//2
    G = s*Q
    width = (Q+1).bit_length()
    mask = (1 << width)-1
    high = 1 << (width*(cap+1))
    v = [0]*(2*G+Q+1)
    f = [0]
    for j in range(1,len(v)):
        if j%p == 0:
            v[j] = 1 + v[j//p]
        f.append(f[-1]+v[j])
    choose = [[comb(i,j) for j in range(i+1)] for i in range(len(v))]
    odd = [1]
    for j in range(1,G+1):
        odd.append(odd[-1]*(2*j-1))

    # Integer scale: 12^h (2h+m)! . Lower bounds use Minkowski, the
    # one-point value, and the coefficient recurrence only.
    lo = [[max(0, f[2*h+m] - h//s - f[h//s]) for h in range(G+1)]
          for m in range(Q+1)]
    lo[0] = [f[2*h]-f[h] for h in range(G+1)]

    def splits(m,h):
        for a in range((m-1)//2+1):
            b = m-1-a
            for i in range((h//2 if a==b else h)+1):
                j = h-i
                A,B = 2*i+a,2*j+b
                yield a,i,b,j,A,f[A+B]-f[A]-f[B],a==b and i==j

    for m in range(1,Q+1):
        for h in range(G+1):
            N = 2*h+m
            z = v[N-1]+lo[m][h-1] if h else 10**5
            if z > lo[m][h]:
                for a,i,b,j,A,bv,same in splits(m,h):
                    z = min(z, bv+lo[a][i]+lo[b][j])
                    if z <= lo[m][h]:
                        break
                lo[m][h] = max(lo[m][h], z)

    def digits(key):
        while key:
            off = ((key & -key).bit_length()-1)//width*width
            c = (key>>off)&mask
            yield off,c
            key -= c<<off

    @lru_cache(maxsize=60000)
    def cv(key):
        return sum(f[c] for _,c in digits(key))

    def compact(z,e):
        M = p**e
        out = {}
        for k,x in z.items():
            x %= M
            if x:
                c = cv(k)
                if c<e and x%p**(e-c):
                    out[k] = x
        return out

    class Limit(Exception):
        pass

    def check(size=0):
        if monotonic()-start > seconds or size>110000:
            raise Limit

    def deriv(z,e):
        out = {}
        for key,x in z.items():
            for off,c in digits(key):
                if off == width*cap and key>=high:
                    continue
                k = key+(mask<<off)
                out[k] = out.get(k,0)+c*x
        check(len(out))
        return compact(out,e)

    @lru_cache(maxsize=1200)
    def jet(m,h,e):
        if e <= lo[m][h]:
            return {}
        check()
        if m==0:
            return {1<<(width*3*h): odd[h]%p**e}
        if e > lo[m][h]+1:
            jet(m,h,e-1)
        M = p**e
        N = 2*h+m
        z = {}
        for a,i,b,j,A,bv,same in splits(m,h):
            l,r = lo[a][i],lo[b][j]
            if bv+l+r>=e:
                continue
            U = jet(a,i,e-bv-r)
            if not U:
                continue
            V = jet(b,j,e-bv-lo[a][i])
            if not V:
                continue
            # At most one child can contain a high-index jet.
            W = [(key,y) for key,y in V.items() if key<high]
            c = choose[N-1][A]*(pow(2,-1,M) if same else 1)%M
            for idx,(key,x) in enumerate(U.items()):
                if idx%64==0:
                    check(len(z))
                cx = c*x
                for k,y in (W if key>=high else V.items()):
                    w = key+k
                    z[w] = z.get(w,0)+cx*y
        z = deriv(compact(z,e),e)
        if h and v[N-1]+lo[m][h-1]<e:
            ee = e-v[N-1]
            w = jet(m,h-1,ee)
            for _ in range(3):
                w = deriv(w,ee)
            for k,y in w.items():
                z[k] = z.get(k,0)+(N-1)*y
        z = compact(z,e)
        if not z:
            lo[m][h] = max(lo[m][h],e)
        else:
            def val(x):
                a = 0
                while x%p==0:
                    x//=p
                    a+=1
                return a
            lo[m][h] = max(lo[m][h],min(cv(k)+val(x) for k,x in z.items()))
        return z

    # Point the unrestricted leaf and set its x-variable to 1. Multiplying
    # F by X^2 then acts as (1+D)^2 on the remaining jets. Here D raises
    # bounded jet degrees, so 1+D is integrally invertible by a finite sum.
    # In particular the zero test is equivalent for pointed H and pointed F.
    def counts(m,g):
        # Eligible labeled-degree orbits with the largest degree designated
        # as the tail, including eligible orbits with *all* entries <= cap.
        dim = 3*g+m-2
        def rec(left,d,t):
            if d==cap:
                b = dim-t-d*left
                return int(b >= (d if left else 2))
            ans=0
            for k in range(left+1):
                if k==left:
                    ans+=int(dim-t-k*d>=d)
                else:
                    ans+=rec(left-k,d+1,t+k*d)
            return ans
        return rec(m,2,0)

    try:
        for q in sorted(set([p, min(3*p,Q), Q])):
            h=s*q
            for m in sorted(set([q-1,q])):
                e=f[2*h+m]-q
                z=jet(m,h,e)
                print("p,q,g,m,cap,eligible orbits,precision,nonzero labeled H orbits:",
                      p,q,h,m,cap,counts(m,h),e,len(z),
                      "seconds",round(monotonic()-start,1),flush=True)
                if z:
                    for key,x in list(z.items())[:3]:
                        ds=[(off//width,c) for off,c in digits(key)]
                        for _,c in ds:
                            x*=factorial(c)
                        print("H orbit",ds,"scaled residue",x%p**e,flush=True)
                    return
    except Limit:
        print("resource limit; last incomplete (p,q,m,cap):",p,q,m,cap,flush=True)
    finally:
        jet.cache_clear()
        cv.cache_clear()

test(5,25,3,44)
test(5,25,5,62)
test(5,25,7,60)
test(7,49,3,57)
test(7,49,5,56)
```
