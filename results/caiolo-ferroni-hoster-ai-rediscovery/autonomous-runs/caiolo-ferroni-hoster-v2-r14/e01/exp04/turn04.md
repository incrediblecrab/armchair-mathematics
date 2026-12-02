```python
from itertools import product, combinations_with_replacement
from functools import reduce

# Allow every line size and every cluster size to vary independently.
ranks = [tuple(i+1 for i in range(6) if m & (1<<i)) for m in range(64)]
comp = [tuple(y-x for x,y in zip((0,)+s,s)) for s in ranks]
ix = {c:i for i,c in enumerate(comp)}
pairs = [[(ix[tuple(j for j in u if j)],
           ix[tuple(a-j for a,j in zip(c,u) if a>j)])
          for u in product(*(range(a+1) for a in c))] for c in comp]
terminal = [m.bit_length() for m in range(64)]
unit = (1,)+(0,)*63
zero = (0,)*64

def mul(A,B):
    return tuple(sum(A[i]*B[j] for i,j in p) for p in pairs)

def diff(A,B):
    return tuple(a-b for a,b in zip(A,B))

def cap4(A):
    return tuple(A[m] if h<4 else A[m^8] if h==4 else 0
                 for m,h in enumerate(terminal))

def val(A):
    return min((h for h,a in zip(terminal,A) if a),default=7)

def line(n):
    return tuple(0 if h>2 else n if m&1 else 1
                 for m,h in enumerate(terminal))

def gamma(A):
    v=list(A)
    for i in range(6):
        for m in range(64):
            if m & (1<<i):
                v[m]-=v[m^(1<<i)]
    g=[0]*4
    for s in range(32):
        if not (s & (s<<1)):
            g[s.bit_count()]+=v[63^s]
    return tuple(g)

def forms(g):
    a,b,c,d=g
    return d,a-b+c-d,-512*a+64*b-8*c+d,a

def disc(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def cluster(ns):
    return cap4(reduce(mul,map(line,ns),unit))

L=line(2)
D=diff(line(3),L)
P=diff(L,unit)
K=cluster((2,2))
# Two mandatory lines per cluster; every other line contributes
# 1 + P + (n-2)D. Capping at 4 uses only input terminal ranks <=3.
mods=set()
for i,b,c in product(range(3),range(4),range(4)):
    if 1<=i+b+c<=3:
        A=cap4(reduce(mul,[L]*(2-i)+[D]*(i+c)+[P]*b,unit))
        if A!=zero:
            mods.add(A)
assert all(val(A)>=1 for A in mods)
mandatory=[K]+sorted(mods)
extra=sorted(mods|{diff(K,unit)})
print('cluster deviation types by valuation:',
      {v:sum(val(A)==v for A in mods) for v in (1,2,3,4)})
print('base forms',forms(gamma(mul(K,K))),flush=True)

# All terms of two mandatory cluster factors and arbitrary optional ones.
# Terms with >6 selected optional factors have valuation >6 and are zero.
level={mul(A,B) for A,B in combinations_with_replacement(mandatory,2)}-{zero}
totneg=[0]*4
for j in range(7):
    rows=[forms(gamma(A)) for A in level]
    counts=[sum(r[i]<0 for r in rows) for i in range(4)]
    print('optional factors',j,'distinct nonzero vectors',len(level),
          'component minima',tuple(map(min,zip(*rows))),
          'negative counts',counts,flush=True)
    totneg=[a+b for a,b in zip(totneg,counts)]
    if j<6:
        level={mul(A,B) for A in level for B in extra if val(A)+val(B)<=6}-{zero}
print('total negative counts',totneg)
example=((2,5),(3,7,9),(2,2,4,11))
g=gamma(reduce(mul,map(cluster,example),unit))
print('heterogeneous example',example,'gamma',g,'discriminant',disc(g))
```
