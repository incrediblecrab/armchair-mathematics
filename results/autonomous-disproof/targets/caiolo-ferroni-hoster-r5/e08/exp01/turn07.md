```python
from itertools import product
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

def inverse_anchor(name, q, caps, c, n, expected):
    start = monotonic()
    N = len(c)
    special = {sum(1 << i for i in C) for C in caps}
    R = [min(q,m.bit_count())-(m in special) for m in range(1<<N)]
    r = q+sum(c)
    levels = [tuple(range(h+1))+(s,) for h,s in zip(c,n)]
    shape = tuple(map(len,levels))
    def rank(a):
        return sum(min(h,t) for h,t in zip(c,a))+R[
            sum(1<<i for i in range(N) if a[i]>c[i])]
    # No occupancy strictly between c_i and n_i can be flat.
    # Test every other occupancy directly by single-element rank increments.
    flat_ranks = []
    actual_flats = 0
    for a in product(*levels):
        k = rank(a)
        if all(rank(a[:i]+(t+1,)+a[i+1:])>k for i,t in enumerate(a) if t<n[i]):
            flat_ranks.append(k)
            w = 1
            for v,t in zip(n,a):
                w *= comb(v,t)
            actual_flats += w
        else:
            flat_ranks.append(-1)
    ranks = np.array(flat_ranks)
    inds = [np.flatnonzero(ranks==k) for k in range(r+1)]
    assert len(inds[0])==len(inds[-1])==1
    nonflat = ranks<0
    blank = np.zeros(len(ranks),dtype=object)
    edges = [[(i,j,comb(n[h]-a,b-a))
              for i,a in enumerate(lv) for j,b in enumerate(lv) if j>i]
             for h,lv in enumerate(levels)]

    def zeta(f):
        z = f.copy().reshape(shape)
        for h in range(N):
            t = np.moveaxis(z,h,0)
            for i,j,w in edges[h]:
                if w==1:
                    t[i] += t[j]
                else:
                    t[i] += w*t[j]
        z = z.reshape(-1)
        z[nonflat] = 0
        return z

    # Powers of the strict kernel, applied to the indicator of the top:
    # lambda = S D^{-1} Z^{-1} D Z S, S_ii=(-1)^rank, D_ii=Q^rank.
    # Therefore -bar(lambda)^(-1) = sum_{j=0}^r ((lambda-I)/(Q-1))^j.
    # Packing is only for the final polynomial: intermediate values are
    # actual integers at Q, so no digit assumption is made in the inverse.
    K = 16 + r*(1+sum(n).bit_length())
    Q = 1<<K
    f = blank.copy()
    f[inds[r]] = 1
    total = f.copy()
    for top in range(r,0,-1):
        sf = f.copy()
        sf[ranks%2==1] *= -1
        z = zeta(sf)
        rhs = blank.copy()
        for k in range(top+1):
            rhs[inds[k]] = z[inds[k]]*(1<<(K*k))
        y = rhs.copy()
        for k in range(top,0,-1):
            col = blank.copy()
            col[inds[k]] = y[inds[k]]
            y -= zeta(col)-col
        assert np.array_equal(zeta(y),rhs)
        nxt = blank.copy()
        for k in range(top+1):
            sign = (-1)**k
            shift = K*k
            mask = (1<<shift)-1
            for j in inds[k]:
                b = y[j]
                assert b&mask == 0
                t,rem = divmod(sign*(b>>shift)-f[j],Q-1)
                assert rem==0
                nxt[j] = t
        assert not any(nxt[inds[top]])
        total += nxt
        f = nxt

    h = total[inds[0][0]]
    H = tuple((h>>(K*j))&(Q-1) for j in range(r))
    assert h>>(K*r)==0 and H==H[::-1]
    G = []
    for j in range((r-1)//2+1):
        G.append(H[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(G)))
    assert tuple(G)==expected
    x = sp.Symbol("x")
    P = sp.Poly.from_list(H[::-1],x,domain=sp.QQ)
    sf = P.sqf_part()
    st = sf.sturm()
    def variations(values):
        s = [sp.sign(v) for v in values if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    counts = tuple(variations(w) for w in (
        [p.LC()*(-1)**p.degree() for p in st],
        [p.TC() for p in st], [p.LC() for p in st]))
    print(name,"c",c,"n",n,"flat orbits",sum(map(len,inds)),
          "actual flats",actual_flats,"gamma",G,"H* squarefree degree",sf.degree(),
          "Sturm variations (-inf,0,+inf)",counts,"seconds",round(monotonic()-start,2),flush=True)

legs = ((0,1),(2,3),(4,5),(6,7))
VC = [legs[i]+legs[j] for i in range(4) for j in range(i) if (i,j)!=(3,2)]
A = (17833584325360,335445813542498873,116182775941700647499,5887390230555025272530,
     75823893597202556872627,292735575056711995326494,323189380463032083438062,70919811805643206569606)
B = (12215881434637,201623190941632345,65938182616781093768,3219849916174893532239,
     40307319070621977172661,151972036858523865691371,164339725642138248462468,35394497235014472446451)
inverse_anchor("Vamos circuit",4,VC,(2,2,2,2,1,1,1,1),(35,35,35,35,13,2,2,2),
               tuple(a+11*b for a,b in zip(A,B)))

PC = ((0,1,2),(3,4,5),(0,4,6),(3,1,6),(0,5,7),(3,2,7),(1,5,8),(4,2,8))
A = (106253018656,1274706427260803,313192032597004369,11593771630984104529,
     106943526422508685411,276510822070292388916,173766844324957648228,12158063102652247432)
B = (62287603560,695561136547406,165425413659916489,5990152043454833770,
     54289940602407404608,138258362544660455256,85710930546430265118,5922339220684799554)
inverse_anchor("non-Pappus basis",3,PC,(2,2,1,2,1,1,1,1,1),(35,35,15,35,2,2,2,2,2),
               tuple(a+13*b for a,b in zip(A,B)))
```
