```python
from math import comb, factorial
from functools import cache
from fractions import Fraction

@cache
def chains(m, mask):
    if not mask:
        return 1
    j = mask.bit_length()
    return comb(m, j) * chains(j, mask ^ (1 << (j - 1)))

def gamma(r, n, h, k):
    top = 1 << (r - 2)
    ordinary = comb(n, r - 1) - comb(h, r - 1) - r*k
    f = [chains(n, s) for s in range(top)]
    f += [chains(h, s) + k*chains(r, s) + ordinary*chains(r-1, s)
          for s in range(top)]
    for j in range(r-1):
        bit = 1 << j
        for s in range(2*top):
            if s & bit:
                f[s] -= f[s ^ bit]
    g = [0] * ((r-1)//2 + 1)
    for s in range(top):
        if not (s & (s << 1)):
            g[s.bit_count()] += f[(2*top-1) ^ s]
    assert g[0] == comb(n-1, r-1) - comb(h-1, r-1) - k
    return tuple(g)

def prefix_counts(n, r):
    # p[h][j][s] counts j-subsets of [0,h) with sum s mod n.
    row = [[0]*n for _ in range(r+1)]
    row[0][0] = 1
    p = [row]
    for v in range(n):
        row = [row[0]] + [
            [row[j][s] + row[j-1][(s-v) % n] for s in range(n)]
            for j in range(1, r+1)]
        p.append(row)
    assert sum(p[n][r]) == comb(n, r)
    return p

def disc(g):
    a,b,c = g[:3]
    if len(g) == 3:
        return b*b - 4*a*c
    d = g[3]
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def scale(g):
    return g[1]**2 if len(g) == 3 else (g[1]*g[2])**2

def polar(F, left, right, degree):
    # Power coefficients of F(left + z*right), by integer Newton interpolation.
    vals = [F(tuple(a+i*b for a,b in zip(left,right))) for i in range(degree+1)]
    coeff = [0]*(degree+1)
    basis = [1]
    for j in range(degree+1):
        term, rem = divmod(vals[0], factorial(j))
        assert not rem
        for i,b in enumerate(basis):
            coeff[i] += term*b
        vals = [v-u for u,v in zip(vals, vals[1:])]
        basis = [u-j*v for u,v in zip([0]+basis, basis+[0])]
    assert coeff[0] == F(left) and coeff[-1] == F(right)
    return coeff

for r in range(5,9):
    degree = 2 if r <= 6 else 4  # homogeneity degree of the discriminant
    stats = {tag: dict(triples=0, tuples=0, certified=0, decreasing=0,
                       nontrivial=0, lower=None, endpoint=None, exceptions=[])
             for tag in ('modular','packing_bound')}
    for n in range(r+2,31):
        p = prefix_counts(n,r)
        for h in range(r,n):
            # Remove modular r-sets with zero or one element outside B.
            K = (p[n][r][0] - p[h][r][0]
                 - sum(p[h][r-1][(-v) % n] for v in range(h,n)))
            U = (comb(n,r-1) - comb(h,r-1)) // r
            assert 0 <= K <= U
            left = gamma(r,n,h,0)
            for tag,end in [('modular',K),('packing_bound',U)]:
                st = stats[tag]
                st['triples'] += 1
                st['tuples'] += end+1
                st['nontrivial'] += (end > 0)
                right = gamma(r,n,h,end)
                if min(*left,*right) <= 0:
                    st['exceptions'].append((n,h,end,'coefficient',left,right))
                    continue
                ds = polar(disc,left,right,degree)
                ss = polar(scale,left,right,degree)
                assert min(ss) > 0
                if min(ds) <= 0:
                    st['exceptions'].append((n,h,end,'polar',ds))
                else:
                    st['certified'] += 1
                # z >= 0 parametrizes the entire segment after division by 1+z.
                lower = min(Fraction(d,s) for d,s in zip(ds,ss))
                item = (lower,n,h,end)
                if st['lower'] is None or item < st['lower']:
                    st['lower'] = item
                for k,g in [(0,left),(end,right)]:
                    item = (Fraction(disc(g),scale(g)),n,h,k,g,disc(g))
                    if st['endpoint'] is None or item < st['endpoint']:
                        st['endpoint'] = item
                bern = [Fraction(x,comb(degree,i)) for i,x in enumerate(ds)]
                if end and all(u>v for u,v in zip(bern,bern[1:])):
                    st['decreasing'] += 1
    for tag,st in stats.items():
        print('rank',r,tag,'triples',st['triples'],'integer tuples',st['tuples'],
              'positive certificates',st['certified'],
              'strictly decreasing raw disc',st['decreasing'],'/',st['nontrivial'])
        print('  normalized disc: certified lower bound',st['lower'],
              'smallest endpoint (ratio,n,h,k,g,disc)',st['endpoint'])
        if st['exceptions']:
            print('  uncertified:',len(st['exceptions']),st['exceptions'][:3])
```
