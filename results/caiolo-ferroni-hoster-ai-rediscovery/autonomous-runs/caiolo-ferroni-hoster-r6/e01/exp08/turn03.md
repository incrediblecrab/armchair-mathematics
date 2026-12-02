```python
from itertools import product
from math import comb, prod

T = sorted((t for t in product(range(6), repeat=3) if sum(t) <= 5), key=sum)
stable = [s for s in range(16) if not s & (s << 1)]
C = [[sum((-1)**(5-h-m.bit_count()) for s in stable
          if s.bit_count() == h and not s & m) for h in range(3)] for m in range(32)]

def box_coefficients(q):
    den = [prod(q**n-q**s for s in range(n)) for n in range(6)]
    G = [[prod(q**n-q**s for s in range(k))//den[k] for k in range(n+1)]
         for n in range(6)]
    factor = [[1]]
    for n in range(5):
        old = factor[-1]
        factor.append([a-q**n*b for a,b in zip([0]+old,old+[0])])
    flags, gam = {}, [{}, {}, {}]
    for k,i,j in T:
        r = k+i+j
        f = {0:1}
        for (l,u,v),fu in flags.items():
            s = l+u+v
            if s and l<=k and u<=i and v<=j:
                n = G[k][l]*G[i][u]*G[j][v]*q**((k-l)*(u+v))
                bit = 1 << (s-1)
                for m,val in fu.items():
                    f[m|bit] = f.get(m|bit,0)+n*val
        flags[k,i,j] = f
        bit = 1 << (r-1) if r else 0
        scale,rem = divmod(den[5],den[k]*den[i]*den[j]*q**(k*(i+j)))
        assert rem == 0
        w = [scale*sum(v*C[m|bit][h] for m,v in f.items()) for h in range(3)]
        for p,cp in enumerate(factor[k]):
            for s,cs in enumerate(factor[i]):
                for z,cz in enumerate(factor[j]):
                    mon = (p+i+j,s+z,z)
                    n = cp*cs*cz
                    for P,c in zip(gam,w):
                        P[mon] = P.get(mon,0)+n*c
    D = {}
    for h,l,mul in [(1,1,1),(0,2,-4)]:
        for (i,j,k),v in gam[h].items():
            for (p,s,t),w in gam[l].items():
                mon = (i+p,j+s,k+t)
                D[mon] = D.get(mon,0)+mul*v*w

    bins = { (base,tail,n): [(j,comb(n,j)*q**(base*(n-j)))
                              for j in range(n+1 if tail else 1)]
            for base in range(5) for tail in (False,True) for n in range(11)}
    out = {}
    def visit(axis,P,cell):
        if axis==3:
            d,a,e = cell
            if d+2*a+e >= 6:
                assert P.get((0,0,0),0)>0, (q,cell)
                out.update({(cell,m):v for m,v in P.items() if v})
            return
        lo,hi = ((1,4),(1,3),(0,3))[axis]
        for base in range(lo,hi+1):
            R = {}
            for m,c in P.items():
                if c:
                    for j,n in bins[base,base==hi,m[axis]]:
                        t = m[:axis]+(j,)+m[axis+1:]
                        R[t] = R.get(t,0)+c*n
            visit(axis+1,R,cell+(base,))
    visit(0,D,())
    return out

# Each flag count inside rank r has q-degree <= binom(r,2) <= 10:
# a rank-s subflat count has degree <= s(r-s).  The scale above is
# polynomial: its q-valuation is nonnegative, and each cyclotomic
# multiplicity is floor(5/m)-floor(k/m)-floor(i/m)-floor(j/m) >= 0.
# The factors' coefficient degrees sum to at most the degree of the
# scale's denominator. Hence raw scaled gamma coefficients have degree
# <= 25+10. Squaring then translating three degrees <=10 gives <=170.
B = 2*(25+10) + 10*(4+3+3)
rows = [box_coefficients(q) for q in range(2,2+B+2)]
keys = sorted(set().union(*(row.keys() for row in rows)))
by_base, failure = {}, []
positive_diffs = 0
max_degree = -1
for key in keys:
    vals = [row.get(key,0) for row in rows]
    co = []
    while vals:
        co.append(vals[0])
        vals = [v-u for u,v in zip(vals,vals[1:])]
    assert co.pop()==0, ("degree bound check",key)
    while co and not co[-1]:
        co.pop()
    assert co
    max_degree = max(max_degree,len(co)-1)
    for base in range(2,31):
        if min(co)>=0:
            by_base[base] = by_base.get(base,0)+1
            positive_diffs += sum(v>0 for v in co)
            break
        if co[0]<0:
            failure.append((key,"negative value",base))
            break
        co = [u+v for u,v in zip(co,co[1:]+[0])]
    else:
        failure.append((key,"unresolved",30))
print("Nonzero box coefficient polynomials:",len(keys),"boxes:",len({c for c,m in keys}))
print("Degree bound:",B,"observed maximum:",max_degree)
print("Newton positivity bases:",by_base,"strictly positive Newton coefficients:",positive_diffs)
print("Uncertified:",len(failure),"examples:",failure[:8])
```
