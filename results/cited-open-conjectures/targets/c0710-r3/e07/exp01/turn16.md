```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod

# Give direct rational pullbacks and independently lift the torsion, without
# using the u-coordinate. Each row is (pole,B,C,K,extra_x,three root pairs).
rows = [
    (30,-1,-2500,-50,50,((2,9),(0,10),(27,34))),
    (15,-4,-9,6,-6,((0,35),(3,30),(5,27))),
    (30,-1,-36,-6,6,((10,15),(0,18),(25,42))),
    (20,17,81,9,153,((0,16),(17,50),(18,25))),
    (30,-1,-4,-2,2,((18,25),(0,26),(27,50))),
]
def square(n): return n >= 0 and isqrt(n)**2 == n
def quadratic(a,b,c):
    if not a:
        assert b
        return {Fraction(-c,b)}
    d=b*b-4*a*c
    return {Fraction(-b+y,2*a) for y in (isqrt(d),-isqrt(d))} if square(d) else set()
for pole,B,C,K,extra,pairs in rows:
    s=tuple(sorted(x for pair in pairs for x in pair))
    i,j=pairs[0]
    # X=K(t-i)(t-j)/(t-pole)^2. Verify X-r=(K-r)(t-v)(t-w)/(t-pole)^2.
    for r,(v,w) in zip((0,B,C),pairs):
        assert -K*(i+j)+2*r*pole==-(K-r)*(v+w)
        assert K*i*j-r*pole*pole==(K-r)*v*w
    y2=K*(K-B)*(K-C)
    assert square(y2)
    xs=(0,B,C,K,extra)
    assert all(square(x*(x-B)*(x-C)) for x in xs)
    ts={Fraction(pole)}
    for x in xs:
        ts |= quadratic(K-x,-K*(i+j)+2*x*pole,K*i*j-x*pole*pole)
    rejected=Counter()
    for t in sorted(ts):
        vals=[t.denominator*n-t.numerator for n in s]
        c=next(v for v in vals if v)
        if min(c*v for v in vals)<0: rejected["mixed signs"]+=1
        elif any(not square(c*v) for v in vals): rejected["nonsquare product"]+=1
        else: raise AssertionError(("admissible!",s,t))
    print("seed",s,"X numerator factors",(K,i,j),"pole",pole,"sqrt multiplier",isqrt(y2),
          "all finite t including pole",list(map(str,sorted(ts))),dict(rejected))
print("benchmark indices:",[i for i in range(57) if square(1+24*i)])

# Count inequivalent 13-index patterns separately from absolute placements.
sym=[0,0,0,2,2,6,2,10,8,22,10,56,0,52,10,132,162,358,32,686,648,1282,10,1356,2080,4422,162,11410,8704,25536,8192,49496,10912,262,10248,72450,8226,230882,133634,721200,524288,377644,139296,270772,163970,155648,2621440,2571662,8388640,16916028,10616970,1050630,35651624,43715024,133120,142611096,176718338]
other=[(0,5,8,9),(0,7,15,16),(0,9,24,25),(0,11,35,36),(0,13,48,49),(0,16,21,25),(0,24,45,49),(0,27,32,35),(0,33,40,49)]
six=[(0,6,11,32,37,43),(0,18,26,29,37,55),(0,3,26,27,50,53),
     (0,11,22,30,41,52),(0,1,11,13,30,45)]
targets=[(0,16,17,18,25,50),(0,18,25,26,27,50)]
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v
def mask(s): return sum(1<<x for x in s)
def rev(s): return tuple(s[-1]-x for x in reversed(s))
def place(s):
    for g in range(1,56//s[-1]+1):
        for a in range(57-g*s[-1]): yield tuple(a+g*i for i in s)
tab=[0]*57**3
for b in other+[(0,23,24,47)]+[(0,i,k-i,k) for k,m in enumerate(sym) for i in bits(m)]:
    for s in place(b):
        for j in range(4):
            for x,y,z in permutations(s[:j]+s[j+1:]):
                tab[(x*57+y)*57+z]|=1<<s[j]
def complete(s):
    m=mask(s); rem=((1<<57)-1)^m
    assert not any(tab[(x*57+y)*57+z]&(1<<w) for x,y,z,w in combinations(s,4))
    for x,y,z in combinations(s,3): rem&=~tab[(x*57+y)*57+z]
    def visit(cur,chosen,pairs,free,need):
        if need==1:
            for x in bits(free): yield cur|(1<<x)
            return
        while free.bit_count()>=need:
            v=free&-free; free-=v; x=v.bit_length()-1; ban=0
            for addr in pairs: ban|=tab[addr+x]
            avail=free&~ban
            if avail.bit_count()>=need-1:
                yield from visit(cur|v,chosen+(x,),pairs+tuple((y*57+x)*57 for y in chosen),avail,need-1)
    yield from visit(m,s,tuple((x*57+y)*57 for x,y in combinations(s,2)),rem,7)
surv={m:2*k+d for k,t in enumerate(targets) for d,b in enumerate((t,rev(t))) for v in place(b) for m in complete(v)}
for bad in other:
    s=rev(bad)
    for v in place(s):
        t=v[0]-((v[-1]-v[0])//s[-1] if s==(0,3,8,35) else 0)
        c=next(x-t for x in v if x!=t)
        m0=mask(v); forbidden=mask(x for x in range(57) if not square(c*(x-t)))
        surv={m:k for m,k in surv.items() if not (m&m0==m0 and m&forbidden)}
for b in six+[rev(six[-1])]:
    for v in place(b):
        w=mask(v); surv={m:k for m,k in surv.items() if m&w!=w}
assert Counter(surv.values())=={0:24,1:24,2:3,3:3}
def canonical(m):
    v=tuple(bits(m)); g=gcd(*(i-v[0] for i in v))
    s=tuple((i-v[0])//g for i in v)
    return min(s,rev(s))
for k,s in enumerate(targets):
    ms=[m for m,j in surv.items() if j//2==k]
    orbits={canonical(m) for m in ms}
    print("target",s,"absolute 13-sets",len(ms),"inequivalent 13-sets",len(orbits),
          "orbit spans",sorted(Counter(v[-1] for v in orbits).items()),
          "example",min(orbits))
join=(0,2,5,7,15,22,26,33,35,40,44,51,56)
print("Overlap with explicitly named block join or its reflection:",
      sum(canonical(m)==canonical(mask(join)) for m in surv))
print("The unnamed historical five-shape and join tables have not been intersected.")
```
