```python
from functools import cache
from math import comb
from collections import Counter

# Independent coefficient extraction: S=y²+z²=1, H=yz.
# [a^q]U is (q+1) for even q and 2(q+1)H for odd q.
# [a^q]V is (q+1)H for even q and (q+1)/2 for odd q.
@cache
def coeff(k,h,q):
    if k == 0:
        return (int(q == 0),)
    useV = int(h > 0)
    out = [0]*(k+1)
    for a in range(q+1):
        shift = useV ^ (a%2)
        w = a+1 if a%2 == 0 else ((a+1)//2 if useV else 2*(a+1))
        for i,c in enumerate(coeff(k-1,h-useV,q-a)):
            out[i+shift] += w*c
    return tuple(out)

@cache
def AB(k,h,j,q):
    A = coeff(k+j,h+j,q)
    B = [0]*len(A)
    if j and k:
        for a in range(1,q+1):
            for i,c in enumerate(coeff(k,h,a)):
                if c:
                    for m,d in enumerate(coeff(j,j,q-a)):
                        B[i+m] += a*c*d
    return A,tuple(B)

@cache
def column(K,p,r,k,h):
    e = p+1-2*k
    assert e >= 0
    out = []
    for j in range(min(r,K-k)+1):
        q = r-j
        if j and e+q < j:
            continue
        A,B = AB(k,h,j,q)
        fac = comb(e+q-1,j-1) if j else 1
        for i,(a,b) in enumerate(zip(A,B)):
            if j:
                val,rem = divmod(fac*(e*a+b),j)
                assert rem == 0
            else:
                val = a
            if val:
                assert i%2 == (p+r)%2
                out.append((k+j,i,val))
    return tuple(out)

def differences(x):
    ans = []
    while x:
        ans.append(x[0])
        x = [b-a for a,b in zip(x,x[1:])]
    return ans

# Direct check from plane-tree shapes, independent of the insertion formula.
# For (1,8) the 1 must be the first root child, so every shape has one labeling.
@cache
def shapes(n):
    if n == 1:
        return ((),)
    return tuple(f for f in forests(n-1))

@cache
def forests(n):
    if n == 0:
        return ((),)
    return tuple((t,)+rest for m in range(1,n+1)
                 for t in shapes(m) for rest in forests(n-m))

def eeoe(t,l=0):
    a,b = (int(l%2==0 and len(t)%2==0),int(l%2==1 and len(t)%2==0))
    for ch in t:
        c,d = eeoe(ch,l+1)
        a,b = a+c,b+d
    return a,b

row = [0]*5
for t in shapes(10):
    a,b = eeoe(t)
    if a//2 == 0:
        row[b//2] += 1
assert row == [1,30,81,30,1]
print("Direct (1,8), total shapes and i=0 row:",len(shapes(10)),row)

def verify(s):
    K = 4+s
    # Fixed tail threshold C = 8+s for EVERY suffix, proved jointly in
    # the fresh block size and prefix size. No empirical cutoff shifts.
    C = 8+s

    @cache
    def W(suf,p,k,h):
        if not suf:
            return (-16,4,-1)[(h-s)//2] if k==K else 0
        return apply(suf[1:],p,suf[0],k,h)

    def apply(suf,p,r,k,h):
        return sum(v*W(suf,p+r,l,i) for l,i,v in column(K,p,r,k,h))

    counts = Counter()
    mins = {}
    zerobase = []
    def save(kind, tables, suf, r0):
        for (k,h,p0),T in tables:
            counts[kind,"positive"] += sum(d>0 for D in T for d in D)
            counts[kind,"zero"] += sum(d==0 for D in T for d in D)
            if k in (0,1):
                key = kind,("empty" if k==0 else "k=1")
                rec = T[0][0],(r0,)+suf,p0,h
                if key not in mins or rec < mins[key]:
                    mins[key] = rec
                if not rec[0]:
                    zerobase.append((key,rec))
    def coords(u,minp):
        for k in range(1,K+1):
            p0 = max(1,2*k-1,minp)
            p0 += (u-p0)%2
            for h in range(u,k+1,2):
                yield k,h,p0

    frontier = [()]
    for depth in range(1,7):
        nxt = []
        for suf in frontier:
            m = sum(suf)
            for rp in (0,1):
                r0 = C+(rp-C)%2
                u = (s-rp-m)%2
                tables = []
                coord = list(coords(u,0))
                if u==0:
                    coord.append((0,0,0))
                for k,h,p0 in coord:
                    dp = K-k if k else 0
                    rows = []
                    for b in range(3*K+2):
                        r = r0+2*b
                        if k:
                            D = differences([apply(suf,p0+2*a,r,k,h) for a in range(dp+2)])
                            assert D.pop()==0
                        else:
                            D = [apply(suf,0,r,0,0)]
                        rows.append(D)
                    T = []
                    for seq in zip(*rows):
                        D = differences(list(seq))
                        assert D.pop()==0
                        assert min(D)>=0,(s,suf,r0,k,h,D)
                        T.append(D)
                    tables.append(((k,h,p0),T))
                save("joint",tables,suf,r0)

            for r in range(1,C):
                u = (s-m-r)%2
                # A profile with no earlier blocks must be evaluated even
                # if its formal nonempty-prefix cone has a negative coordinate.
                if u==0 and m+r>=C:
                    v = apply(suf,0,r,0,0)
                    assert v>=0,(s,(r,)+suf,v)
                    save("finite",[((0,0,0),[[v]])],suf,r)
                    counts["finite empty checks"] += 1
                tables = []
                for k,h,p0 in coords(u,C-m-r):
                    D = differences([apply(suf,p0+2*a,r,k,h) for a in range(K-k+2)])
                    assert D.pop()==0
                    if min(D)<0:
                        nxt.append((r,)+suf)
                        break
                    tables.append(((k,h,p0),[[d] for d in D]))
                else:
                    save("finite",tables,suf,r)
        print("s, depth, unresolved:",s,depth,sorted(nxt),flush=True)
        if not nxt:
            break
        frontier = nxt
    else:
        raise AssertionError("unclosed frontier")

    print("s, coefficient counts:",s,dict(counts))
    print("minimum constant Newton coefficients on k=1 and on x:",mins)
    print("zero constant coefficients at those anchors:",len(zerobase),zerobase[:12],flush=True)

for s in (0,1):
    verify(s)
    column.cache_clear()
```
