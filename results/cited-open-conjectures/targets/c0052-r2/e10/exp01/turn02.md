```python
from functools import cache
from fractions import Fraction
from math import comb, isqrt

# Independent coefficient extraction: with S=1, the coefficient of a^n
# in each of U,V is a single monomial in H.
@cache
def coeff(l, b, q):
    if l == b == 0:
        return (int(q == 0),)
    out = [0] * (l+b+1)
    for n in range(q+1):
        if l:
            shift = n % 2
            weight = (n+1) * (1+shift)
            prev = coeff(l-1, b, q-n)
        else:
            shift = 1 - n % 2
            weight = n+1 if shift else (n+1)//2
            prev = coeff(l, b-1, q-n)
        for h, v in enumerate(prev):
            out[h+shift] += weight*v
    return tuple(out)

@cache
def kernel(k, h, j, q):
    if j == 0:
        return tuple((b,v,0) for b,v in enumerate(coeff(k-h,h,q)) if v)
    A, B = [0]*(k+j+1), [0]*(k+j+1)
    for n in range(q+1):
        for u, x in enumerate(coeff(k-h,h,n)):
            if x:
                for v, y in enumerate(coeff(0,j,q-n)):
                    A[u+v] += x*y
                    B[u+v] += n*x*y
    return tuple((b,x,y) for b,(x,y) in enumerate(zip(A,B)) if x or y)

def diffs(seq):
    ans = []
    while seq:
        ans.append(seq[0])
        seq = [(d-a,e-b,f-c) for (a,b,c),(d,e,f) in zip(seq,seq[1:])]
    return ans

def check(s):
    K, R = 5+s, 10+s
    units = ((1,0,0),(0,1,0),(0,0,1))
    D, lo, hi = (64,384,768) if s else (1,19,22)
    full = (1 << (hi-lo+1))-1

    def span(left, right):
        left, right = max(lo,left), min(hi,right)
        return 0 if left > right else ((1 << (right-left+1))-1) << (left-lo)

    def cut(T):
        a,b,d = T
        if a > 0:
            discr = b*b-4*a*d
            if discr < 0:
                return 0
            rad = isqrt(D*D*discr)
            return span(-((rad-D*b)//(2*a)), (D*b+rad)//(2*a))
        if a == 0:
            if b > 0:
                return span(-((-D*d)//b),hi)
            if b < 0:
                return span(lo,D*d//b)
            return full if d <= 0 else 0
        return sum(1 << (u-lo) for u in range(lo,hi+1)
                   if D*b*u-a*u*u-D*D*d >= 0)

    @cache
    def pull(tail,p,k,h):
        if not tail:
            return units[(h-s)//2] if k == K and h in (s,s+2,s+4) else (0,0,0)
        return insert(tail[0],tail[1:],p,k,h)

    def insert(r,tail,p,k,h):
        e = p+1-2*k
        assert e >= 0
        A = B = C = 0
        for j in range(0 if tail else K-k, min(r,K-k)+1):
            q = r-j
            if j and e+q < j:
                continue
            z = comb(e+q-1,j-1) if j else 1
            for b,x,y in kernel(k,h,j,q):
                if j:
                    v, rem = divmod(z*(e*x+y),j)
                    assert rem == 0
                else:
                    v = x
                if v:
                    aa,bb,cc = pull(tail,p+r,k+j,b)
                    A += v*aa
                    B += v*bb
                    C += v*cc
        return A,B,C

    def certify(tail,r0,unbounded):
        mask = full
        m = sum(tail)
        parity = (s-m-r0)%2
        for k in range(K+1):
            if k == 0:
                if parity or m+r0 < R:
                    continue
                p0, dp = 0, 0
            else:
                p0 = max(1,2*k-1,R-m-r0)
                p0 += (parity-p0)%2
                dp = K-k
            for h in range(parity,k+1,2):
                grid = [diffs([insert(r0+2*y,tail,p0+2*x,k,h)
                               for x in range(dp+1)])
                        for y in range(3*K+1 if unbounded else 1)]
                for col in zip(*grid):
                    for T in diffs(list(col)):
                        mask &= cut(T)
                        if not mask:
                            return 0
        return mask

    leaves = []
    front = [()]
    history = []
    direct = 0
    while front:
        nxt = []
        for tail in front:
            for r in range(1,R+2):
                mask = certify(tail,r,r>=R)
                suf = (r,)+tail
                if mask:
                    leaves.append((mask,("tail" if r>=R else "fixed",suf)))
                else:
                    assert r < R, ("unbounded hole",suf)
                    nxt.append(suf)
                    if sum(suf)>=R and sum(suf)%2==s:
                        T = pull(suf,0,0,0)
                        mask = cut(T)
                        assert mask, ("direct profile not certified by palette",suf,T)
                        leaves.append((mask,("empty-prefix",suf)))
                        direct += 1
        history.append(len(nxt))
        assert len(history)<=12
        front = nxt

    # Compress the exact grid intervals into a small witness menu.
    intervals = []
    for mask, label in leaves:
        a = lo+(mask & -mask).bit_length()-1
        b = lo+mask.bit_length()-1
        assert mask == span(a,b)
        intervals.append((a,b,label))
    print("parity",s,"unresolved",history,"closed branches",len(leaves)-direct,
          "extra direct profiles",direct)
    remaining = list(intervals)
    menu = []
    while remaining:
        a0, end, label = min(remaining,key=lambda I:I[1])
        group = [I for I in remaining if I[0]<=end]
        left = max(I[0] for I in group)
        w = min(range(left,end+1),key=lambda u:(Fraction(u,D).denominator,u))
        menu.append(w)
        print("  c =",Fraction(w,D),"covers",len(group),
              "group intersection",str(Fraction(left,D)),str(Fraction(end,D)),
              "smallest-upper-end branch",label)
        remaining = [I for I in remaining if I[0]>end]
    assert all(any(a<=w<=b for w in menu) for a,b,_ in intervals)
    print("menu", [str(Fraction(w,D)) for w in menu])
    print("one block",pull((R,),0,0,0),"all singletons",pull((1,)*R,0,0,0))
    pull.cache_clear()

for s in (0,1):
    check(s)
```
