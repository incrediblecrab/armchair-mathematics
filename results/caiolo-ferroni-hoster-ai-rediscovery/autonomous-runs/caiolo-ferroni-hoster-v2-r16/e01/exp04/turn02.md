```python
from math import prod
from collections import defaultdict

# Split c=n-s into c=1,...,5 and c>=6. In part b=min(c,6),
# Y=q^s=q^(7-b)(1+y), X=q^n=q^7(1+y)(1+z).
# Here y=q^(s-7+b)-1; z=0 for b<6, z=q^(c-6)-1 for b=6.
# Both are nonnegative integers. Certify signs on the larger integer orthants.
stable = [S for S in range(32) if not S & (S << 1)]
weight = [[sum((-1)**(6-j-T.bit_count()) for S in stable
               if S.bit_count() == j and not S & T) for j in range(4)]
          for T in range(64)]
ranks = [[i for i in range(1,7) if T & (1 << (i-1))] for T in range(64)]

def differences(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [tuple(v-u for u,v in zip(a,b)) for a,b in zip(seq,seq[1:])]
    return out

def orthant_rows(q):
    D = [1]
    for k in range(1,7):
        D.append(D[-1]*(q**k-1))
    L = q**15*D[6]
    W = defaultdict(lambda: [0]*4)
    for T in range(1,64):
        rr = ranks[T]
        i,m = rr[0],rr[-1]
        den = q**(m*(m-1)//2)*prod(D[v-u] for u,v in zip([0]+rr,rr))
        h,rem = divmod(L,den)
        assert not rem
        for j in range(4):
            W[i,m][j] += h*weight[T][j]
    powers = [q**k for k in range(8)]
    def value(X,Y):
        px,py = [1],[1]
        for k in range(6):
            px.append(px[-1]*(X-powers[k]))
            py.append(py[-1]*(Y-powers[k]))
        g = [L*w for w in weight[0]]
        for i in range(1,7):
            f = px[i]-py[i]
            for m in range(i,7):
                if m>i:
                    f *= X-powers[m-1]
                for j,w in enumerate(W[i,m]):
                    g[j] += w*f
        return tuple(v*(-q)**j for j,v in enumerate(g))
    table = {}
    for b in range(1,7):
        zlength = 1 if b<6 else 7
        slabs = [differences([value(powers[7]*(1+y)*(1+z), powers[7-b]*(1+y))
                              for y in range(7)]) for z in range(zlength)]
        for iy in range(7):
            for iz,row in enumerate(differences([s[iy] for s in slabs])):
                table[b,iy,iz] = row
    return table

def certificate(rows):
    # Vector entries are Newton coefficients of L gamma_j (-q)^j.
    # Require the constant Newton coefficient strictly signed in each part;
    # all other coefficients need only be weakly signed.
    ns,ps = set(range(1,97)),set(range(1,97))
    ends = [True,True]
    for strict,row in rows:
        a,b,c,d = row
        ends[0] &= a>0 if strict else a>=0
        ends[1] &= d<0 if strict else d<=0
        for h in ns | ps:
            v = ((d*h+32*c)*h+1024*b)*h+32768*a
            if v>0 or (strict and v==0):
                ns.discard(h)
            if v<0 or (strict and v==0):
                ps.discard(h)
    pairs = [(h,k) for h in sorted(ns) for k in sorted(ps) if h<k]
    return ends, (pairs[0] if pairs else None), sorted(ns),sorted(ps)

def fixed(q):
    tab = orthant_rows(q)
    return certificate((iy==iz==0,row) for (_,iy,iz),row in tab.items())

# Degree bound in q: L has degree 36; each L/den is polynomial by
# Gaussian multinomial divisibility and has degree <=36. The numerator
# uses <=6 factors of degree <=7. Substituting t=-qh/32 adds <=3.
# Thus 82 forward-difference coefficients in q suffice exactly.
def tail(Q):
    tabs = [orthant_rows(q) for q in range(Q,Q+82)]
    def rows():
        for key in tabs[0]:
            _,iy,iz = key
            for iq,row in enumerate(differences([tab[key] for tab in tabs])):
                yield iy==iz==iq==0,row
    return certificate(rows())

for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,97):
    ends,pair,ns,ps = fixed(q)
    print("q",q,"end signs",ends,"separators",pair,
          "negative h range",(min(ns),max(ns)) if ns else None,
          "positive h range",(min(ps),max(ps)) if ps else None,flush=True)
for Q in (8,16,32,64):
    ends,pair,ns,ps = tail(Q)
    print("ALL integer q >=",Q,"end signs",ends,
          "negative h",ns,"positive h",ps,"separators",pair,flush=True)
    if pair and all(ends):
        break
```
