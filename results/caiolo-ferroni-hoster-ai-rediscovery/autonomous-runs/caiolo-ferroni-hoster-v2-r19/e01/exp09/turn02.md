```python
from itertools import product
from math import comb, prod
from collections import defaultdict, Counter

types = sorted((u for u in product(range(6), repeat=3) if sum(u)<=5), key=sum)
stable = [s for s in range(16) if not (s & (s<<1))]
weights = [[sum((-1)**((31^s).bit_count()-m.bit_count())
                for s in stable if s.bit_count()==j and not (s&m))
            for j in range(3)] for m in range(32)]

def numerator(q):
    # Return Delta * (q^10 prod_{s=1}^5(q^s-1))^2 as a polynomial
    # in U=q^a, V=q^(b-a), W=q^c. No interpolation or divisions in U,V,W.
    polys = [[1]]
    den = [1]
    for h in range(5):
        old = polys[-1]
        polys.append([x-q**h*y for x,y in zip([0]+old,old+[0])])
        den.append(prod(q**(h+1)-q**l for l in range(h+1)))
    G = [[sum(x*q**(n*l) for l,x in enumerate(polys[i]))//den[i]
          for i in range(6)] for n in range(6)]
    flags = {}
    g = [defaultdict(int) for _ in range(3)]
    for v in types:
        i,j,k = v
        r = sum(v)
        f = {0:1}
        for (ii,jj,kk), old in flags.items():
            h = ii+jj+kk
            if h==0 or h>=r or ii>i or jj>j or kk>k:
                continue
            n = G[i][ii]*G[j][jj]*G[k][kk]*q**((k-kk)*(ii+jj))
            for m,val in old.items():
                t = m | (1<<(h-1))
                f[t] = f.get(t,0)+n*val
        flags[v] = f
        bit = 1<<(r-1) if r else 0
        denv = den[i]*den[j]*den[k]*q**(k*(i+j))
        scale,rem = divmod(den[5],denv)
        assert rem==0
        local = [scale*sum(val*weights[m|bit][l] for m,val in f.items())
                 for l in range(3)]
        for x,y,z in product(range(i+1),range(j+1),range(k+1)):
            coeff = polys[i][x]*polys[j][y]*polys[k][z]
            e = (x+y,y,i+j+z)
            for l in range(3):
                g[l][e] += local[l]*coeff
    d = defaultdict(int)
    for l,m,factor in ((1,1,1),(0,2,-4)):
        for (i,j,k),v in g[l].items():
            for (p,s,t),w in g[m].items():
                d[i+p,j+s,k+t] += factor*v*w
    return {e:v for e,v in d.items() if v},den[5]

def substitute(d,axis,n,tail,q):
    # Variable on this axis is q^n for a singleton, q^n*(1+u) for a tail.
    out = defaultdict(int)
    powers = [q**(n*h) for h in range(11)]
    for e,v in d.items():
        h=e[axis]
        v*=powers[h]
        for j in range(h+1 if tail else 1):
            t=e[:axis]+(j,)+e[axis+1:]
            out[t]+=comb(h,j)*v
    return {e:v for e,v in out.items() if v}

def boxes(d,q,bounds):
    def rec(p,axis,box):
        if axis==3:
            yield box,p
            return
        start = (1,0,1)[axis]
        for n in range(start,bounds[axis]+1):
            tail = n==bounds[axis]
            yield from rec(substitute(p,axis,n,tail,q),axis+1,box+(n,))
    return rec(d,0,())

for q in (2,4,16,257):
    d,M = numerator(q)
    v = sum(x*q**(i+5*k) for (i,j,k),x in d.items())//M**2
    if q==2: assert v==25299211517952
    for bounds in ((3,3,2),(5,5,5),(8,9,5)):
        bad = []
        badterms = Counter()
        for box,p in boxes(d,q,bounds):
            if sum((2*box[0],box[1],box[2]))<7 and all(a<b for a,b in zip(box,bounds)):
                continue
            if min(p.values(),default=0)<0:
                bad.append(box)
                badterms.update(e for e,v in p.items() if v<0)
        print("q, tail thresholds for (a,b-a,c), #failed, examples, most common negative monomials:",
              q,bounds,len(bad),bad[:6],badterms.most_common(3))
        if not bad: break
```
