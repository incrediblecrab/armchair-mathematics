```python
from functools import cache
from math import comb

# Sharpen the L certificate: find the actual parity-wise minima and check
# whether the depth bounds 4 and 5 are necessary for the gamma-coordinate cone.
@cache
def f(k,h,q):
    if k == 0:
        return (int(q == 0),)
    v = int(h > 0)
    out = [0]*(k+1)
    for a in range(q+1):
        m = v ^ (a % 2)
        c = a+1 if a%2 == 0 else ((a+1)//2 if v else 2*(a+1))
        for i,b in enumerate(f(k-1,h-v,q-a)):
            out[i+m] += c*b
    return tuple(out)

@cache
def ab(k,h,j,q):
    A = f(k+j,h+j,q)
    B = [0]*len(A)
    if k and j:
        for a in range(1,q+1):
            for i,c in enumerate(f(k,h,a)):
                for l,b in enumerate(f(j,j,q-a)):
                    B[i+l] += a*c*b
    return A,B

@cache
def column(K,p,r,k,h):
    e = p+1-2*k
    out = []
    for j in range(min(r,K-k)+1):
        q = r-j
        if j and e+q < j:
            continue
        A,B = ab(k,h,j,q)
        for i,(a,b) in enumerate(zip(A,B)):
            if j:
                c,rem = divmod(comb(e+q-1,j-1)*(e*a+b),j)
                assert rem == 0
            else:
                c = a
            if c:
                out.append((k+j,i,c))
    return tuple(out)

def differences(x):
    out = []
    while x:
        out.append(x[0])
        x = [b-a for a,b in zip(x,x[1:])]
    return out

for s in (0,1):
    K,C = 4+s,8+s
    unresolved = {(),(1,),(2,),(3,),(1,1),(1,2),(2,1),(1,1,1)}
    if s:
        unresolved |= {(4,),(5,),(1,3),(2,2),(3,1),(1,1,2),(1,2,1),(2,1,1),(1,1,1,1)}

    @cache
    def W(suf,p,k,h):
        if not suf:
            return (-16,4,-1)[(h-s)//2] if k==K else 0
        r = suf[0]
        return sum(c*W(suf[1:],p+r,l,i) for l,i,c in column(K,p,r,k,h))

    # Every nonempty prefix has a positive integer k=1 coordinate:
    # the initial x -> k=1 coefficient is [a^(r-1)]V, and subsequently
    # staying at k=1 uses [a^r]U or [a^r]V, always positive.
    # All other coordinates have nonnegative weights on certified branches.
    minfinite = minjoint = minempty = None
    def smaller(old,x):
        return x if old is None else min(old,x)

    for suf in sorted(unresolved):
        m = sum(suf)
        for r in range(1,C):
            b = (r,)+suf
            if b in unresolved:
                continue
            p0 = max(1,16+s-m-r)
            p0 += (s-m-r-p0)%2
            D = differences([W(b,p0+2*a,1,p0%2) for a in range(K+1)])
            assert D[-1]==0 and min(D)>=0
            minfinite = smaller(minfinite,(D[0],b,p0))
            assert m+r < 16+s  # no finite empty-prefix case in the large-N range
        for rp in (0,1):
            r0 = C+(rp-C)%2
            u = (s-rp-m)%2
            p0 = 1 if u else 2
            # The verified mixed Newton table makes this a quadrant minimum.
            minjoint = smaller(minjoint,(W((r0,)+suf,p0,1,u),(r0,)+suf,p0))
            if not u:
                r1 = max(C,16+s-m)
                r1 += (rp-r1)%2
                minempty = smaller(minempty,(W((r1,)+suf,0,0,0),(r1,)+suf))

    print("parity",s,"L lower bounds for N>=16+s:",
          "finite/nonempty",minfinite,"joint/nonempty",minjoint,"joint/empty",minempty)

    # Exhaust the remaining range, recording *all* minimizing profiles.
    best = None
    argmin = []
    count = 0
    def visit(p,profile,F):
        global best,argmin,count
        if p>=C and p%2==s:
            a,b,c = (F.get((K,s+2*i),0) for i in range(3))
            if a or b or c:
                count += 1
                ell = 4*b-16*a-c
                if best is None or ell<=best:
                    if ell!=best:
                        argmin = []
                    best = ell
                    argmin.append((profile,(a,b,c),(a,4*a+b,6*a+2*b+c,4*a+b,a),b*b-4*a*c))
        for r in range(1,16-p):
            B = {}
            for (k,h),v in F.items():
                for l,i,c in column(K,p,r,k,h):
                    B[l,i] = B.get((l,i),0)+v*c
            visit(p+r,profile+(r,),B)
    visit(0,(),{(0,0):1})
    print("small profiles checked",count,"minimum",best,"all minimizers",argmin)
    assert min(minfinite[0],minjoint[0],minempty[0])>best

    # Prefix size 5, gamma coordinate x^4 yz. For a suffix of K-1
    # singletons only the path increasing k at every step reaches k=K.
    suf = (1,)*(K-1)
    print("depth necessity: s, suffix, prefix p,k,h, pulled-back L =",
          s,suf,(5,1,1),W(suf,5,1,1))
    assert W(suf,5,1,1)==-24
    W.cache_clear()
    column.cache_clear()
```
