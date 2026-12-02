```python
from itertools import product
from functools import cache
from math import comb

# Compute Gamma symbolically in the four class sizes, using the binomial
# basis. A descendant chain leaves a full clone class at most once.
C = cache(comb)
BITS = 6
MASK = (1 << BITS) - 1

@cache
def E(q):
    # Gamma of 1+x+...+x^q, in formal symmetric degree q.
    return tuple((-1)**i * C(q-i, i) for i in range(q//2+1))

def mul(p, q, sign):
    out = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += sign*a*b
    return tuple(out)

@cache
def boolean(k):
    if k == 0:
        return (1,)
    p = [0]*(k//2+1)
    for j in range(k):
        q = mul(boolean(j), E(k-j), (-1)**(k-j+1))
        for i,z in enumerate(q):
            p[i] += C(k,j)*z
    return tuple(p)

def add(D, key, vec, scale, length):
    p = D.get(key)
    if p is None:
        p = D[key] = [0]*length
    for i,z in enumerate(vec):
        p[i] += scale*z

def symbolic(slots, fixedB):
    u,s,v,w = slots
    r = sum(slots)
    var = (True, fixedB is None, True, True)
    base = (u+s+1, s if fixedB is None else fixedB, s+v+1, w)
    # Strictly exceed the cap for every symbolic A/B/C reference class.
    # Proper flats never use all reference D's.
    ref = (base[0], s+1 if fixedB is None else fixedB, base[2], r)
    def abc(a,b,c):
        return min(a+b+c,s+a+c,u+s+c,s+v+a,u+s+v)
    def occ(n,cap):
        return sorted(set(range(min(n+1,cap))) | {n})
    flats = []
    for a,b,c in product(occ(ref[0],u+s),occ(ref[1],s),occ(ref[2],s+v)):
        k = abc(a,b,c)
        if ((a<ref[0] and abc(a+1,b,c)==k) or
            (b<ref[1] and abc(a,b+1,c)==k) or
            (c<ref[2] and abc(a,b,c+1)==k)):
            continue
        flats.extend((k+d,(a,b,c,d)) for d in range(r-k))
    flats.sort()
    flats.append((r,ref))
    rows, decorated, booleans = [], {}, {}
    for j,G in flats:
        top = (j == r)
        if not top and sum(G) == j:
            if j not in booleans:
                booleans[j] = {0:boolean(j)}
            P = booleans[j]
        else:
            P = {}
            ncoeff = (j-int(top))//2+1
            g0,g1,g2,g3 = G
            for k,F,Q in rows:
                gap = j-k
                if gap <= 0:
                    continue
                a,b,c,d = F
                if a>g0 or b>g1 or c>g2 or d>g3:
                    continue
                shift,mult = 0,1
                for l in range(4):
                    if F[l] == G[l]:
                        continue
                    if var[l] and G[l] == ref[l]:
                        # Q does not depend on n_l: F is partial in l.
                        shift += F[l] << (BITS*l)
                    else:
                        mult *= C(G[l],F[l])
                key = (id(Q),gap,top)
                if key not in decorated:
                    kernel = E(gap-int(top))
                    decorated[key] = [(h,mul(vec,kernel,(-1)**(gap+1)))
                                      for h,vec in Q.items()]
                for h,vec in decorated[key]:
                    add(P,h+shift,vec,mult,ncoeff)
        rows.append((j,G,P))

    # Vandermonde: binom(base+p,j) = sum_l binom(base,j-l) binom(p,l).
    for i in range(4):
        if not var[i]:
            continue
        T = {}
        unit = 1 << (i*BITS)
        for h,vec in P.items():
            j = (h//unit)&MASK
            for delta in range(min(base[i],j)+1):
                add(T,h-delta*unit,vec,C(base[i],delta),ncoeff)
        P = T
    return base,{h:vec for h,vec in P.items() if any(vec)}

def specialize(P, offsets):
    out = [0]*len(P[0])
    for h,vec in P.items():
        n = 1
        for i,x in enumerate(offsets):
            n *= C(x,(h>>(i*BITS))&MASK)
        for i,z in enumerate(vec):
            out[i] += n*z
    return out

probes = {
    5: [(1,4)], 6: [(25,256)],
    7: [(11,256),(19,32)], 8: [(5,256),(1,4)],
    9: [(9,2048),(17,128),(31,32)], 10: [(9,2048),(19,256),(7,16)]
}

for r in range(5,11):
    m = (r-1)//2
    forms = [[1]+[0]*m]
    for j,(a,b) in enumerate(probes[r],1):
        forms.append([(-1)**j*(-a)**i*b**(m-i) for i in range(m+1)])
    forms.append([0]*m+[1])
    least, least_base = [None]*(m+1), [None]*(m+1)
    charts = polys = failing_charts = failing_polys = 0
    first = None
    for s in range(2,r-2):
        for u in range(1,r-s-1):
            for v in range(u,r-s-u):
                slots = (u,s,v,r-u-s-v)
                # B=0,...,s-1 separately; last chart covers every B>=s.
                for B in [*range(s),None]:
                    base,P = symbolic(slots,B)
                    if slots == (1,2,1,1) and B == 1:
                        assert P[0] == [48,650,339]
                    if slots == (1,2,1,1) and B is None:
                        assert P[0] == [64,838,430]
                        assert specialize(P,(0,1,0,0)) == [80,1024,519]
                    if slots == (1,6,1,2) and B is None:
                        sizes = (9,65537,65544,2)
                        assert specialize(P,tuple(x-y for x,y in zip(sizes,base))) == [
                            62419610787379806182385961932,
                            31418584333787311438113076399932,
                            840818883532240734169579577931311,
                            3451906513156144608445644995331002,
                            2035408608066040806695018703630764]
                    charts += 1
                    fail = False
                    for h,vec in P.items():
                        polys += 1
                        vals = [sum(a*b for a,b in zip(form,vec)) for form in forms]
                        for i,y in enumerate(vals):
                            least[i] = y if least[i] is None else min(least[i],y)
                            if h == 0:
                                least_base[i] = y if least_base[i] is None else min(least_base[i],y)
                        if min(vals)<0 or (h==0 and min(vals)==0):
                            fail = True
                            failing_polys += 1
                            if first is None:
                                first = (slots,B,tuple((h>>(BITS*i))&MASK for i in range(4)),vec,vals)
                    failing_charts += fail
    print("rank",r,"charts",charts,"nonzero Newton polynomials",polys,
          "failed charts/polynomials",(failing_charts,failing_polys),
          "min signed forms",least,"min constant-index forms",least_base,
          "first failure",first,flush=True)
```
