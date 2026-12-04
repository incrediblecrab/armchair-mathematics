```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt

# Upgrade the four-cut overlap audit: produce actual integer progressions
# for every oriented four-subset of the 54 marked patterns. This checks
# arbitrary sound four-index cuts, not just cuts obtained by rank descent.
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
def norm(s):
    g=gcd(*(i-s[0] for i in s)); return tuple((i-s[0])//g for i in s)
def sq(n): return n>=0 and isqrt(n)**2==n
tab=[0]*57**3
for b in other+[(0,23,24,47)]+[(0,i,k-i,k) for k,m in enumerate(sym) for i in bits(m)]:
    for s in place(b):
        for j in range(4):
            for x,y,z in permutations(s[:j]+s[j+1:]):
                tab[(x*57+y)*57+z]|=1<<s[j]
def complete(s):
    m=mask(s); rem=((1<<57)-1)^m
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
        m0=mask(v); forbidden=mask(x for x in range(57) if not sq(c*(x-t)))
        surv={m:k for m,k in surv.items() if not (m&m0==m0 and m&forbidden)}
for b in six+[rev(six[-1])]:
    for v in place(b):
        w=mask(v); surv={m:k for m,k in surv.items() if m&w!=w}
assert Counter(surv.values())=={0:24,1:24,2:3,3:3}

# x-coordinates on the translated symmetric model from the turn-9 search.
data="""
1 7 1;1 10 98;1 11 4;1 12 324;1 14 64;1 22 2;1 23 49;1 27 324;1 28 4900;1 29 4;1 30 3750;1 38 -676;1 39 -1369;1 40 1024;1 41 1;1 51 324;1 52 900;
2 5 2;2 9 7938;2 25 -20;2 29 -33282/121;
3 10 12;3 13 81;3 14 2;3 22 6;3 23 -169;3 25 4107;
4 11 4;4 15 3;4 19 484;4 21 324;4 29 4;4 33 8448;4 43 103243;
5 17 5;5 22 2;5 28 320;5 29 9;5 33 507;
6 13 2;6 29 6;6 35 80;6 37 150;7 10 576;7 11 7;7 18 576;
8 11 392;8 19 2312;8 41 2312;9 13 27;9 22 12;
10 29 90;10 33 15;10 41 2450;11 12 48;11 14 -169;11 15 75;11 17 11;11 18 54;11 19 484;11 20 320;11 29 4;11 30 50;11 31 484;11 32 3600;11 37 3025;11 41 -1369;
12 19 507;12 29 -400;12 31 -32448/49;13 20 20;13 43 -1681;14 19 14;14 33 336;15 32 200;16 29 784;17 18 54;17 29 57188;18 19 1452;
19 22 2;19 23 171;19 29 43681/4;19 30 80;19 31 484;19 33 3;20 23 11132;20 29 -720;21 22 2268;21 34 14;22 23 3971;22 25 242;22 27 6;22 31 32798
"""
sx={(int(i),int(j)):F(x) for line in data.split(';') for i,j,x in [line.split()]}
def add(P,Q,R):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    m=(sum((x-r)*(x-s) for r,s in combinations(R,2))/(2*y) if x==w else (v-y)/(w-x))
    xx=m*m+sum(R)-x-w
    return xx,m*(x-xx)-y
def neg(P): return (P[0],-P[1]) if P is not None else None
sub={m:{norm(v) for v in combinations(bits(m),4)} for m in surv}
wanted=set.union(*sub.values())
witness={}; steps=Counter()
for s in sorted({min(b,rev(b)) for b in wanted}):
    _,i,j,k=s; K=i*j*k; R=(-j*k,-i*k,-i*j); P=F(0),F(K)
    G=P
    if k==i+j:
        x=sx[i,j]-i*j
        y2=(x-R[0])*(x-R[1])*(x-R[2])
        assert sq(y2.numerator) and sq(y2.denominator)
        G=x,F(isqrt(y2.numerator),isqrt(y2.denominator))
    D=add(G,G,R); S=D
    need=wanted&{s,rev(s)}
    for n in range(1,33):
        for W in (add(P,S,R),add(P,neg(S),R)):
            if W is None or not W[0]: continue
            r=W[0]/K
            v,u=r.denominator,r.numerator
            q,a=u*v,v*v
            b=s
            if q<0:
                a+=q*k; q=-q; b=rev(s)
            if b not in need: continue
            assert q>0 and all(sq(a+q*t) for t in b)
            witness[b]=q,a
            need.remove(b)
            steps[n]+=1
        if not need: break
        S=add(S,D,R)

print("Oriented primitive four-shapes needed / directly witnessed:",len(wanted),len(witness))
print("Witness multiplier histogram:",sorted(steps.items()))
print("Missing shapes:",sorted(wanted-witness.keys())[:30])
fully=[m for m,sh in sub.items() if sh<=witness.keys()]
print("13-sets passing EVERY valid four-index exclusion, by direct witnesses:",len(fully))
print("By oriented target:",sorted(Counter(surv[m] for m in fully).items()))
for m in fully:
    for w in combinations(bits(m),4):
        b=norm(w); q,a=witness[b]
        g=(w[-1]-w[0])//b[-1]
        Q=g*q; A=g*g*a-Q*w[0]
        assert Q>0 and all(sq(A+Q*t) for t in w)
print("Actual four-index placements verified (counted with parent multiplicity):",715*len(fully))
print("None of these four-subset certificates implies five-cut immunity.")
```
