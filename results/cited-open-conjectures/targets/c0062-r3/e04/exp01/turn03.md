```python
from functools import cache
from itertools import accumulate, product, groupby
from collections import Counter
from math import comb, factorial
from fractions import Fraction
from time import monotonic

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,) + v for i in range(min(n, cap), 0, -1)
                 for v in parts(n-i, i))

@cache
def dom(l, m):
    return sum(l) == sum(m) and all(a >= b for a, b in
        zip(accumulate(l + (0,)*len(m)), accumulate(m)))

def D(l):
    return sum(v*(v-1)//2 for v in l)

def stat(l):
    return sum(i*v for i,v in enumerate(l))

@cache
def cols(l):
    return tuple(sum(v > j for v in l) for j in range(max(l, default=0)))

@cache
def prev(l, r):
    return tuple(tuple(i for i in v if i) for v in
        product(*(range(b,a+1) for a,b in zip(l, l[1:]+(0,))))
        if sum(v) == sum(l)-r)

@cache
def factors(l, v):
    # Macdonald horizontal-strip branching, product b_v/b_l on R minus C.
    a,b = cols(l),cols(v)
    cnt = Counter()
    for i,small in enumerate(v):
        if small == l[i]:
            continue
        for j in range(small):
            if a[j] != b[j]:
                continue
            av,al,g = small-j-1,l[i]-j-1,a[j]-i-1
            cnt[av,g+1] += 1
            cnt[al+1,g] += 1
            cnt[av+1,g] -= 1
            cnt[al,g+1] -= 1
    return tuple(sorted((a,b,e) for (a,b),e in cnt.items() if e))

@cache
def branch(l,m):
    return tuple((v,factors(l,v)) for v in prev(l,m[-1]) if dom(v,m[:-1]))

def evaluator(q,t,mod):
    mask = mod-1
    @cache
    def fact(a,b):
        return (1-pow(q,a,mod)*pow(t,b,mod)) & mask
    @cache
    def power(a,b,e):
        f = fact(a,b)
        assert e>0 or f%2
        return pow(f,e,mod)
    @cache
    def weight(fs):
        y = 1
        for a,b,e in fs:
            y = y*power(a,b,e) & mask
        return y
    @cache
    def mono(l,m):
        if l == m:
            return 1
        return sum(weight(fs)*mono(v,m[:-1]) for v,fs in branch(l,m)) & mask
    def hook(l):
        y = 1
        for i,v in enumerate(l):
            for j in range(v):
                y = y*fact(v-j-1,cols(l)[j]-i) & mask
        return y
    return mono,hook

@cache
def weights(p,d):
    return tuple(d**(p-r)*(d+1)**r for r in range(p+1))

@cache
def sign(b):
    if min(b)>=0:
        return '+', ()
    if max(b)<=0:
        return '-', ()
    # y=x-floor(x), s=y/(1-y). After multiplying by (1+s)^p
    # the ascending power coefficients are binom(p,r)*b[r].
    import sympy as S
    z = S.Symbol('z')
    p = len(b)-1
    coeff = [comb(p,r)*v for r,v in enumerate(b)]
    while not coeff[0]:
        coeff.pop(0)
    poly = S.Poly.from_list(coeff[::-1],gens=z)
    roots = poly.intervals(inf=0,eps=S.Rational(1,2**20))
    if not roots:
        return ('+' if coeff[0]>0 else '-'), ()
    return 'root', tuple((str(a),str(c),m) for (a,c),m in roots)

def chambers(l,m,h):
    n = sum(l)
    layers = [(p,[(a,v[n-1-p]) for a,v in enumerate(h) if v[n-1-p]])
              for p in reversed(range(n))]
    layers = [(p,v) for p,v in layers if v]
    result = []
    for i in range(D(l)+1):
        for p,row in layers:
            b = [0]*(p+1)
            for a,v in row:
                if a>i:
                    break
                for r,w in enumerate(weights(p,i-a)):
                    b[r] += v*w
            if not any(b):
                # If sum h_a (x-a)^p vanishes identically, its derivatives
                # vanish too, killing all lower k-powers from this layer.
                continue
            assert i<D(l), (l,m,i,'exterior')
            s,roots = sign(tuple(b))
            result.append((i,p,s,tuple(b),roots))
            break
        else:
            if i<D(l):
                result.append((i,-1,'0',(),()))
    return result

def run(n, only=None):
    start = monotonic()
    P = parts(n,n)
    rows = {l:[m for m in P if dom(l,m) and (not only or dom(m,only[1]))]
            for l in P if len(l)>1 and (not only or l==only[0])}
    top = max(map(D,rows))
    # Integer packing: ||F(q,t)||_1 <= (n!)^2 2^n via modified
    # Macdonald Schur positivity, character orthogonality and Kostka
    # positivity. Substituting 1-u costs at most another 2^deg_t(F).
    s = 2*factorial(n).bit_length()+2*n+n*(n-1)+4
    B = 1<<s
    low = (1<<(n*s))-1
    mod = 1<<(n*s+2*top+2)
    mask,t = mod-1,1-B
    HL,_ = evaluator(0,t,mod)
    elim = {l:[[(i,h) for i,v in enumerate(ms[:j]) if dom(v,m) and (h:=HL(v,m))]
               for j,m in enumerate(ms)] for l,ms in rows.items()}
    def values(q,ls):
        mono,hook = evaluator(q,t,mod)
        out = {}
        for l in ls:
            v,c = [],hook(l)
            for m,terms in zip(rows[l],elim[l]):
                v.append((c*mono(l,m)-sum(v[i]*h for i,h in terms)) & mask)
            out[l] = v
        mono.cache_clear()
        return out
    data = {l:[] for l in rows}
    for r in range(top+1):
        for l,v in values(2*r,[l for l in rows if r<=D(l)]).items():
            data[l].append(v)
    check = values(2*(top+1),rows)
    div = []
    for i in range(top+1):
        den = (1<<i)*factorial(i)
        tw = (den & -den).bit_length()-1
        odd,M = den>>tw,mod>>tw
        div.append((tw,odd,M,(-pow(M,-1,odd))%odd if odd>1 else 0))
    counts, degrees, exceptional = Counter(), Counter(), []
    pairs = mixed = empty = 0
    for l,matrix in data.items():
        for j,(m,samples) in enumerate(zip(rows[l],zip(*matrix))):
            if only and m!=only[1]:
                continue
            w,cs = list(samples),[]
            for i in range(len(samples)):
                tw,odd,M,inv = div[i]
                assert w[0]%(1<<tw)==0
                x = w[0]>>tw
                cs.append(((x+M*((x*inv)%odd))//odd) & low)
                w = [(b-a)&mask for a,b in zip(w,w[1:])]
            h = [cs[-1]]
            for i in range(len(cs)-2,-1,-1):
                h = ([(cs[i]-2*i*h[0])&low] +
                     [(a-2*i*b)&low for a,b in zip(h,h[1:])] + [h[-1]])
            assert (sum(v*(2*(top+1))**a for a,v in enumerate(h))&low)==(check[l][j]&low)
            jet = []
            for z in h:
                col = []
                for _ in range(n):
                    v = z&(B-1)
                    if v>=B//2:
                        v -= B
                    col.append(v)
                    z = (z-v)>>s
                jet.append(col)
            assert all(sum(c)==0 for c in zip(*jet))
            assert l==m or not any(jet[0])
            rr = chambers(l,m,jet)
            pairs += 1
            empty += not any(p>=0 for i,p,ss,b,roots in rr)
            for i,p,ss,b,roots in rr:
                counts[ss] += 1
                if p>=0:
                    degrees[p] += 1
                    mixed += min(b)<0<max(b)
                if ss not in ('+','0'):
                    exceptional.append((l,m,i,p,ss,b,roots))
            if only:
                print("pair",l,m,"chambers (first i,last i,k-degree,sign)",
                      [(block[0][0],block[-1][0],p,ss)
                       for (p,ss),g in groupby(rr,key=lambda v:v[1:3])
                       for block in [list(g)]],flush=True)
                active = [r for r in rr if r[2]=='+']
                if active:
                    i,p,ss,b,_ = active[len(active)//2]
                    lead = Fraction(sum(comb(p,r)*v for r,v in enumerate(b)),2**p*factorial(p))
                    k,d = 256,256*i+128
                    assert k//2 > stat(l)+n+stat(m)
                    A = sum(v*comb(d-a*k+n-jj-1,n-jj-1)
                            for a,col in enumerate(jet) if a*k<=d
                            for jj,v in enumerate(col))
                    print("midpoint x",Fraction(2*i+1,2),"k-degree",p,
                          "leading coefficient",lead,"k,d,A",k,d,A,flush=True)
    print("n",n,"pairs",pairs,"all-zero interior pairs",empty,
          "chambers",dict(counts),"mixed Bernstein",mixed,
          "degrees",sorted(degrees.items()),"exceptions",len(exceptional),
          "first exceptions",exceptional[:4],"seconds",round(monotonic()-start,2),flush=True)

for n,special in [(10,None),(11,None),(12,None),
                  (15,((6,4,4,1),(5,4,3,2,1))),
                  (19,((7,5,5,2),(5,4,4,3,3)))]:
    run(n,special)
```
