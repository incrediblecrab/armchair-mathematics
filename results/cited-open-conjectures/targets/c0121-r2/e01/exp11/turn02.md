```python
from math import comb, gcd
from functools import lru_cache
from random import Random

rng = Random(260811)

def search(r, s, trials):
    k = r+s
    def C(a,b):
        return comb(a,b) if 0 <= b <= a else 0

    @lru_cache(None)
    def trans(a,b):
        return tuple(tuple((u,C(r-v,u)*C(s-a+v,b-u))
                           for u in range(max(0,b-s),min(r,b)+1)
                           if C(r-v,u)*C(s-a+v,b-u))
                     for v in range(r+1))

    def step(v,a,b):
        out = [0]*(r+1)
        T = trans(a,b)
        for i,z in enumerate(v):
            if z:
                for j,w in T[i]:
                    out[j] += z*w
        return out

    def half(length, cap, cut, left, style):
        # From the external odd endpoint to the shared even cut. Varying
        # the odd height nearest the cut alternates the other odd heights.
        d = k-cut
        width = rng.randint(1,min(cap,d, rng.choice([2,4,cap])))
        end = rng.choice([width,cap,rng.randint(width,cap)])
        inner = rng.choice([d,d,rng.randint(width,d)])
        H = []
        for i in range(length):
            if i == 0:
                v = min(end,d) if length == 1 else end
            elif i == length-1:
                v = inner
            elif style == 0:
                v = inner
            elif style == 1:
                v = end + (inner-end)*i//(length-1)
            elif style == 2:
                v = [end,inner][i%2]
            elif style == 3:
                v = rng.randint(min(end,inner),max(end,inner))
            elif style == 4:
                v = end if i < length//2 else inner
            else:
                v = rng.randint(width,k)
            H.append(v)
        E = []
        for a,b in zip(H,H[1:]):
            maxeven = k-max(a,b)
            slack = rng.choice([0,0,0,0,1,2]) if style else 0
            E.append(max(0,maxeven-slack))
        E.append(cut)
        signs = [(-1)**(length-1-i) for i in range(length)]
        B = [v-width if sign == 1 else v for v,sign in zip(H,signs)]
        lo,hi = -k,k
        for i,(b,sign) in enumerate(zip(B,signs)):
            ub = min(k-E[i], cap if i == 0 else k-E[i-1])
            l,h = (-b,ub-b) if sign == 1 else (b-ub,b)
            lo,hi = max(lo,l),min(hi,h)
        assert lo <= 0 <= width <= hi
        base = [b+lo*t for b,t in zip(B,signs)]
        rows = []
        for z in range(hi-lo+1):
            odds = [a+z*t for a,t in zip(base,signs)]
            v = [0]*(r+1)
            v[odds[0] if left else 0] = C(cap,odds[0])
            for i,(a,b) in enumerate(zip(odds,E)):
                if i:
                    v = step(v,E[i-1],a)
                v = step(v,a,b)
            if not left:
                # Right completions per specific cut subset, not summed
                # over all subsets with the same first-strip count.
                for u in range(r+1):
                    den = C(r,u)*C(s,cut-u)
                    if den:
                        v[u],rem = divmod(v[u],den)
                        assert not rem
                    else:
                        assert not v[u]
            rows.append(v)
        return base,E,rows

    counts = {}
    best = None
    blocked = mixed = triples = 0
    for it in range(trials):
        n = rng.choice([7,9,11,15,19,25,33,49,65])
        m = (n-1)//2
        ell = rng.choice([1,m,m//2 or 1,rng.randint(1,m)])
        cut = k-rng.choice([1,min(2,k),r,min(s,k),rng.randint(1,k)])
        style = rng.randrange(6)
        A,E,L = half(ell,r,cut,True,style)
        B,F,R = half(m+1-ell,s,cut,False,rng.choice([style,style,rng.randrange(6)]))
        coeff = [0]*(len(L)+len(R)-1)
        for i,l in enumerate(L):
            for j,t in enumerate(R):
                v = sum(x*y for x,y in zip(l,t))
                blocked += int(not v and any(l) and any(t))
                coeff[i+j] += v
        counts[n] = counts.get(n,0)+1
        mixed += int(sum(any(l[u] for l in L) and any(t[u] for t in R)
                         for u in range(r+1)) >= 2)
        p = next((i for i,v in enumerate(coeff) if v),len(coeff))
        z = next((i for i in reversed(range(len(coeff))) if coeff[i]),-1)
        gap = any(not v for v in coeff[p:z+1])
        bad = gap
        for i in range(p+1,z):
            a,c,b = coeff[i-1:i+2]
            if a*b:
                triples += 1
                num,den = c*c,a*b
                if best is None or num*best[1] < den*best[0]:
                    g = gcd(num,den)
                    best = (num//g,den//g,n,2*ell)
                bad |= num < den
        if bad:
            left = [v for pair in zip(A,E) for v in pair]
            right = [v for pair in zip(B,F) for v in pair]
            h = [0]+left+list(reversed(right[:-1]))+[0]
            D = [r]+[k]*(n-2)+[s]
            alpha = [h[i]+h[i+2]-D[i] for i in range(n)]
            qmin = alpha[2*ell-1]
            alpha[2*ell-1] = 'q'
            print("DEFECT n,r,s,j,alpha,q_start,coefficients:",
                  n,r,s,2*ell,alpha,qmin,coeff,flush=True)
            return False
    print("r,s",r,s,"slices per rank",sorted(counts.items()),
          "positive-neighbor tests",triples,"obstructed height pairs",blocked,
          "multi-state slices",mixed,"min ratio (num,den,n,j)",best,flush=True)
    return True

for r,s,trials in [(1,1,3000),(1,3,4000),(1,8,5000),(1,20,5000),
                    (2,3,4000),(2,8,4000),(3,6,3500),(4,4,3000),
                    (4,10,2500),(6,9,2000)]:
    if not search(r,s,trials):
        break
```
