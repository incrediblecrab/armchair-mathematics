```python
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt

sym = [0,0,0,2,2,6,2,10,8,22,10,56,0,52,10,132,162,358,32,686,648,1282,10,1356,2080,4422,162,11410,8704,25536,8192,49496,10912,262,10248,72450,8226,230882,133634,721200,524288,377644,139296,270772,163970,155648,2621440,2571662,8388640,16916028,10616970,1050630,35651624,43715024,133120,142611096,176718338]
other=[(0,5,8,9),(0,7,15,16),(0,9,24,25),(0,11,35,36),(0,13,48,49),
       (0,16,21,25),(0,24,45,49),(0,27,32,35),(0,33,40,49)]
targets=[(0,16,17,18,25,50),(0,18,25,26,27,50)]
def reflect(s): return tuple(s[-1]-x for x in reversed(s))
def mask(s): return sum(1<<x for x in s)
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m-=v
def placements(s):
    for g in range(1,56//s[-1]+1):
        for a in range(57-g*s[-1]):
            yield tuple(a+g*i for i in s)
def norm(s):
    a=s[0]; g=gcd(*(i-a for i in s[1:]))
    return tuple((i-a)//g for i in s)
four=other+[(0,i,k-i,k) for k,v in enumerate(sym) for i in bits(v)]
fours={v for s in four for v in placements(s)}
assert len(fours)==8636
by3=defaultdict(int)
for s in fours:
    for j in range(4):
        by3[s[:j]+s[j+1:]]|=1<<s[j]
# Indexed array eliminates tuple sorts and hash lookups inside recursion.
D=57
tab=[0]*(D**3)
for (x,y,z),m in by3.items():
    for i,j,k in ((x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)):
        tab[(i*D+j)*D+k]=m
FULL=(1<<57)-1
def completions(seed):
    m=mask(seed)
    rem=FULL^m
    for v in combinations(seed,3): rem&=~by3.get(v,0)
    def visit(cur,chosen,pairs,free,need):
        if need==1:
            for x in bits(free): yield cur|(1<<x)
            return
        while free.bit_count()>=need:
            b=free&-free; free-=b; x=b.bit_length()-1
            ban=0
            for addr in pairs: ban|=tab[addr+x]
            avail=free&~ban
            if avail.bit_count()>=need-1:
                yield from visit(cur|b,chosen+(x,),pairs+tuple((y*D+x)*D for y in chosen),
                                 avail,need-1)
    yield from visit(m,seed,tuple((x*D+y)*D for x,y in combinations(seed,2)),rem,7)

# Independently recover the five-cuts forced by the *permitted* orientation
# of the nine finite-slope nonsymmetric four-shapes. They are not assumed
# to be the unnamed 119 historical five-shapes.
def add(P,Q,roots):
    if P is None: return Q
    if Q is None: return P
    x,y=P; w,v=Q
    if x==w and y==-v: return None
    m=(sum((x-r)*(x-s) for r,s in combinations(roots,2))/(2*y)
       if x==w else (v-y)/(w-x))
    xx=m*m+sum(roots)-x-w
    return xx,m*(x-xx)-y
def square(n): return n>=0 and isqrt(n)**2==n
finite_shapes={}
for bad in other:
    s=reflect(bad)
    _,i,j,k=s; roots=(-j*k,-i*k,-i*j)
    P=(F(0),F(i*j*k))
    two=[None]+[(F(r),F(0)) for r in roots]
    tors=set(two)
    R=P
    while R not in two:
        tors.update(add(R,Q,roots) for Q in two)
        R=add(R,P,roots)
    assert len(tors) in (12,16)  # maximal by Mazur; rank zero from turn 6
    ts={F(0)}|{-F(i*j*k)/Q[0] for Q in tors if Q and Q[0]}
    good=set()
    for t in ts:
        v=[t.denominator*x-t.numerator for x in s]
        c=next(x for x in v if x)
        if c>0 and all(square(c*x) for x in v): good.add(t)
    assert good
    finite_shapes[s]=good

five=set()
for s,ts in finite_shapes.items():
    for v in placements(s):
        a=v[0]; g=(v[-1]-a)//s[-1]
        tv=[a+g*t for t in ts]
        for x in range(57):
            if x in v: continue
            if any(square(next(t.denominator*i-t.numerator for i in v if i!=t)*
                          (t.denominator*x-t.numerator)) for t in tv):
                continue
            w=tuple(sorted((*v,x)))
            if not any(z in fours for z in combinations(w,4)): five.add(w)
five_masks={mask(s) for s in five}
T=(0,1,11,13,30,45)
tcuts={mask(v) for s in (T,reflect(T)) for v in placements(s)}
print("Verified finite-slope controls (allowed orientation -> all t):",
      [(s,sorted(map(str,ts))) for s,ts in finite_shapes.items()])
print("Five-cuts from these controls alone, after internal four-cut removal:",
      len(five),"placements,",len({norm(s) for s in five}),"oriented primitive shapes",
      flush=True)
marks=Counter(); survivors={}
for idx,s in enumerate(targets):
    for ori,base in enumerate((s,reflect(s))):
        for v in placements(base):
            n=0
            for m in completions(v):
                n+=1
                survivors[m]=survivors.get(m,0)|(1<<(2*idx+ori))
            marks[idx,ori,v[0]]=n
print("Four-cut survivors, counted per marked placement (left translates 0..6):")
for idx,s in enumerate(targets):
    for ori in range(2):
        print(s,ori,[marks[idx,ori,a] for a in range(7)])
print("Union distinct:",len(survivors),"membership masks:",sorted(Counter(survivors.values()).items()),
      flush=True)
survivors={m:c for m,c in survivors.items() if not any(m&v==v for v in tcuts)}
print("After additional T cuts:",len(survivors),flush=True)

# Test five-cuts via the nine possible four-seeds, not C(13,5) tuples.
control_masks=[]
for s,ts in finite_shapes.items():
    for v in placements(s):
        block=0
        for x in range(57):
            if x not in v and mask(tuple(sorted((*v,x)))) in five_masks: block|=1<<x
        if block: control_masks.append((mask(v),block))
survivors={m:c for m,c in survivors.items()
           if not any(m&v==v and m&block for v,block in control_masks)}
print("After independently reconstructed finite-slope five-cuts:",len(survivors),
      "membership masks:",sorted(Counter(survivors.values()).items()),flush=True)
for idx,s in enumerate(targets):
    for base in (s,reflect(s)):
        print("Internal finite-slope five-cuts:",base,
              [w for w in combinations(base,5) if w in five])
if survivors:
    for key in sorted(set(survivors.values())):
        m=next(m for m,c in survivors.items() if c==key)
        print("Representative (not certified to pass historical cuts):",key,tuple(bits(m)))
```
