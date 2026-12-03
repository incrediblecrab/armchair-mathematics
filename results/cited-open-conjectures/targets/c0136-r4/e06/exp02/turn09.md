```python
from collections import Counter
from functools import cache
from math import comb, factorial
from time import monotonic

# Test residue-word cancellation as a polynomial identity, not by sampling.
# Reverse a ranked history. Splitting a cluster of exponent d applies the
# derivation E_k(u_d) = 1/2 sum_i binom(d+k+1,i) u_(k+i) u_(d+2k+1-i).
# Polarization multiplies each jet coefficient by prod_j mult(j)!.
# Consequently F_p[u_0,u_1,...]/(u_0^p,u_1^p,...) represents exactly the
# labeled coefficients mod p; the discarded ideal is stable under every E_k.
def test(p, q, budget, cap):
    start = monotonic()
    s = (p-1)//2
    g = s*q
    def vp(x):
        assert x
        e = 0
        while x % p == 0:
            e += 1
            x //= p
        return e
    f = [vp(factorial(k)) for k in range(g+1)]
    v = [0]+[vp(j) for j in range(1,2*g+q+1)]

    @cache
    def upper(j,h):
        if j==q:
            return f[g-h]
        return max(f[k]+v[j+1+2*(h+k)]+upper(j+1,h+k)
                   for k in range(g-h+1))
    groups = {}
    words = []
    def walk(w,h,e,r):
        j = len(w)
        if e+upper(j,h)<=q:
            return
        if j==q:
            k0 = g-h
            D = factorial(k0)
            H = 0
            for i,k in enumerate(w,1):
                H += k
                D *= factorial(k)*(i+2*H)
            assert k0==0 and vp(D)==q+1
            c = pow(-3,g,p)*pow(2**g*(D//p**(q+1)),-1,p)%p
            sig = tuple(k%p for k in w)
            node = groups.setdefault(sig,{})
            for k in w:
                node = node.setdefault(k,{})
            node[None] = c
            words.append((w,c))
            return
        for k in range(g-h+1):
            t = r+1 if k==s else 0
            walk(w+(k,),h+k,e+f[k]+v[j+1+2*(h+k)]-(t==p),t%p)
    walk((),0,0,0)
    upper.cache_clear()

    width = p.bit_length()
    mask = (1<<width)-1
    inv2 = (p+1)//2
    @cache
    def terms(d,k):
        N = d+k+1
        z = []
        for i in range(N//2+1):
            a,b = k+i,k+N-i
            c = comb(N,i)*(inv2 if a==b else 1)%p
            if c:
                z.append((width*a,width*b,(1<<(width*a))+(1<<(width*b)),c))
        return z

    class Limit(Exception):
        pass
    peak = 0
    def apply(dest,P,k,c):
        nonlocal peak
        for idx,(key,x) in enumerate(P.items()):
            if idx%128==0 and (monotonic()-start>budget or len(dest)>cap):
                raise Limit
            z = key
            while z:
                off = ((z&-z).bit_length()-1)//width*width
                cnt = (z>>off)&mask
                z -= cnt<<off
                u = key-(1<<off)
                a0 = c*x*cnt
                for a,b,inc,y in terms(off//width,k):
                    if ((u>>a)&mask)>=p-1-(a==b) or ((u>>b)&mask)>=p-1:
                        continue
                    w = u+inc
                    dest[w] = dest.get(w,0)+a0*y
        peak = max(peak,len(dest))

    # Intern expressions up to F_p scalars, allowing identical suffix
    # computations to be reused across different residue classes.
    ids,recipes = {},[()]
    def intern(node):
        if None in node:
            return 0,node[None]
        children = [(k,*intern(t)) for k,t in sorted(node.items())]
        c = children[0][2]
        norm = tuple((k,j,a*pow(c,-1,p)%p) for k,j,a in children)
        if norm not in ids:
            ids[norm]=len(recipes)
            recipes.append(norm)
        return ids[norm],c
    roots = [(sig,*intern(tree)) for sig,tree in groups.items()]
    use = Counter(j for row in recipes for k,j,c in row)
    memo = {0:{1:1}}
    def calc(i):
        if i in memo:
            return memo[i]
        dest = {}
        for k,j,c in recipes[i]:
            apply(dest,calc(j),k,c)
        out = {k:x%p for k,x in dest.items() if x%p}
        if use[i]>1 and len(out)<=1200:
            memo[i] = out
        return out
    def degrees(key):
        ds = []
        while key:
            off = ((key&-key).bit_length()-1)//width*width
            c = (key>>off)&mask
            ds.extend([off//width]*c)
            key -= c<<off
        return tuple(ds)
    def labeled(key,x):
        return x*prod_fact(degrees(key))%p
    def prod_fact(ds):
        a = 1
        for c in Counter(ds).values():
            a *= factorial(c)
        return a

    # E_0^2(u_0) polarizes to 2*(x1+x2+x3)^2.
    ctrl = {1:1}
    for _ in range(2):
        t = {}
        apply(t,ctrl,0,1)
        ctrl = {k:x%p for k,x in t.items() if x%p}
    assert {degrees(k):labeled(k,x) for k,x in ctrl.items()} == {
        (0,0,2):2%p,(0,1,1):4%p}

    print("p,q,g,words,classes:",p,q,g,len(words),len(roots),flush=True)
    tested = nonzero = 0
    try:
        # Positive control: this individual word was nonzero in F_25.
        if (p,q)==(5,10):
            w = (2,0,0,1,2,2,2,2,7,2)
            c = dict(words)[w]
            P = {1:c}
            for k in reversed(w):
                tmp = {}
                apply(tmp,P,k,1)
                P = {a:x%p for a,x in tmp.items() if x%p}
            assert P
            key = min(P)
            print("single-word positive control: nonzero orbits",len(P),
                  "labeled degree, weighted coefficient",degrees(key),labeled(key,P[key]),
                  flush=True)
        for sig,i,c in roots:
            P = calc(i)
            tested += 1
            if P:
                nonzero += 1
                if nonzero<=2:
                    key = min(P)
                    print("nonzero class",sig,"orbits",len(P),"labeled degree, residue:",
                          degrees(key),labeled(key,c*P[key]),flush=True)
        print("COMPLETE: classes tested, identically zero, nonzero, peak terms, seconds:",
              tested,tested-nonzero,nonzero,peak,round(monotonic()-start,1),flush=True)
    except Limit:
        print("INCOMPLETE: classes tested, identically zero, nonzero, peak terms, seconds:",
              tested,tested-nonzero,nonzero,peak,round(monotonic()-start,1),flush=True)
    finally:
        terms.cache_clear()

for args in [(5,10,78,180000),(5,11,55,120000),(5,14,47,120000),
             (7,14,92,150000)]:
    test(*args)
```
