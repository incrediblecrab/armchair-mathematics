```python
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial
from time import monotonic

def test(p, q):
    # Extract individual coefficients, not evaluations. Keep q-1 copies of tau_2
    # and sweep both remaining degrees in the maximally resonant n=q+1 slice.
    g = (p-1)*q//2
    def vp(x):
        assert x
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        return e
    t = vp(factorial(2*g+q))
    prec = t-q+3
    M = p**prec
    choose = [[comb(i,j) % M for j in range(i+1)] for i in range(2*g+q+1)]
    odd = [1]
    for h in range(1,g+1):
        odd.append(odd[-1]*(2*h-1) % M)

    def runs(d):
        i = 0
        while i < len(d):
            e = d[i]
            j = bisect_right(d,e,i+1)
            yield i,e,j-i
            i = j

    def decreases(d):
        for i,e,c in runs(d):
            if e:
                yield c, d[:i]+(e-1,)+d[i+1:]

    def shifted(d, k, fn):
        if not k:
            return fn(d)
        return sum(c*shifted(z,k-1,fn) for c,z in decreases(d))

    @cache
    def H(d):
        # [x^d] 12^h (2h+n-1)! (sum x)^2 F_{h,n}.
        n = len(d)
        h, rem = divmod(sum(d)-n+1,3)
        if rem or h<0:
            return 0
        N = 2*h+n-1
        if n == 1:
            return odd[h]
        i = bisect_right(d,1)
        if i and d[i-1] == 1:
            return N*N*H(d[:i-1]+d[i:]) % M
        if d[0] == 0:
            return N*shifted(d[1:],1,H) % M

        ans = (N-1)*shifted(d,3,H) if h else 0
        for c,z in decreases(d):
            blocks = [(e,k) for _,e,k in runs(z)]
            for take in product(*(range(k+1) for e,k in blocks)):
                size = sum(take)
                if not size or 2*size > n:
                    continue
                hi, r = divmod(sum((e-1)*j for (e,k),j in zip(blocks,take))+1,3)
                if r or not 0 <= hi <= h:
                    continue
                I = tuple(e for (e,k),j in zip(blocks,take) for _ in range(j))
                J = tuple(e for (e,k),j in zip(blocks,take) for _ in range(k-j))
                if 2*size == n and I>J:
                    continue
                mult = 1
                for (e,k),j in zip(blocks,take):
                    mult *= comb(k,j)
                if I==J:
                    mult //= 2
                ans += c*mult*choose[N-1][2*hi+size-1]*H(I)*H(J)
        return ans % M

    @cache
    def F(d):
        # Remove (sum x)^2 by triangular coefficient division in the last
        # variable. String and dilaton keep the number of large degrees <= 2.
        n = len(d)
        N = 2*g+n-1
        if n == 1:
            assert d == (3*g-2,)
            return odd[g]
        i = bisect_right(d,1)
        if i and d[i-1] == 1:
            return N*(N-2)*F(d[:i-1]+d[i:]) % M
        if d[0] == 0:
            return N*shifted(d[1:],1,F) % M
        z,b = d[:-1],d[-1]
        return (H(z+(b+2,))
                - 2*shifted(z,1,lambda w: F(w+(b+1,)))
                - shifted(z,2,lambda w: F(w+(b+2,)))) % M

    total = 3*g-q
    start = monotonic()
    vals = []
    for a in range(2,total//2+1):
        b = total-a
        d = (2,)*(q-1)+(a,b)
        assert sum(d)==3*g-3+len(d)
        residue = F(d)
        vals.append((a,b,residue))
        if a==2 and (p,q)==(5,5):
            num,den = 1397337221,594406696550400000
            scale = 12**g*factorial(2*g+q)
            assert scale*num % den == 0 and scale*num//den % M == residue
        if residue % p**(t-q):
            print("EXCESS:",p,g,d,"scaled coefficient",residue,"mod",M,flush=True)
        if a==2 or a%10==0:
            print("progress",p,q,a,"seconds",round(monotonic()-start,1),flush=True)
    hist = Counter(t-vp(r) if r else f"<={t-prec}" for a,b,r in vals)
    print("p,q,g,n,valuation of scale,modulus:",p,q,g,q+1,t,M)
    print("denominator exponent histogram (zero residues give bounds):",dict(hist))
    print("(a,b,scaled coefficient residue):",vals,flush=True)
    H.cache_clear()
    F.cache_clear()

test(5,5)
test(5,25)
```
