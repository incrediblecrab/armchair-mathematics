```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt

# How much five-cut novelty can be proved without knowing the historical
# table? A witnessed five-subset cannot be the subject of any valid
# positive-difference exclusion, regardless of how that exclusion was found.
sym=[0,0,0,2,2,6,2,10,8,22,10,56,0,52,10,132,162,358,32,686,648,1282,10,1356,2080,4422,162,11410,8704,25536,8192,49496,10912,262,10248,72450,8226,230882,133634,721200,524288,377644,139296,270772,163970,155648,2621440,2571662,8388640,16916028,10616970,1050630,35651624,43715024,133120,142611096,176718338]
other=[(0,5,8,9),(0,7,15,16),(0,9,24,25),(0,11,35,36),(0,13,48,49),(0,16,21,25),(0,24,45,49),(0,27,32,35),(0,33,40,49)]
old6=[(0,6,11,32,37,43),(0,18,26,29,37,55),(0,3,26,27,50,53)]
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
    g=gcd(*(i-s[0] for i in s))
    return tuple((i-s[0])//g for i in s)
def sq(n): return n>=0 and isqrt(n)**2==n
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
        m0=mask(v); forbidden=mask(x for x in range(57) if not sq(c*(x-t)))
        surv={m:k for m,k in surv.items() if not (m&m0==m0 and m&forbidden)}
for b in old6:
    for v in place(b):
        w=mask(v); surv={m:k for m,k in surv.items() if m&w!=w}
assert len(surv)==56

five={m:{norm(v) for v in combinations(bits(m),5)} for m in surv}
wanted=set.union(*five.values())
core={norm(v) for s in targets for b in (s,rev(s)) for v in combinations(b,5)}
print("Distinct oriented five-subshapes of 56 marked patterns:",len(wanted),
      "of the four oriented seeds:",len(core),flush=True)

# Choose a short three-hit conic chart. Search both remaining index tests
# exactly. A sieve miss is never used to certify nonrealizability.
ps=(11,13,17,19,23,29,31)
qr={p:{x*x%p for x in range(p)} for p in ps}
tables=[(p,[[mask(x+56 for x in range(-56,57) if (a+q*x)%p in qr[p])
             for a in range(p)] for q in range(p)]) for p in ps]
known={}
def search(shapes,V):
    charts=defaultdict(dict)
    for s in shapes-known.keys():
        h,i,k=min(combinations(s,3),key=lambda p:(p[2]-p[0],p[1]-p[0],p))
        x,y=(t-h for t in s if t not in (h,i,k))
        charts[i-h,k-h][x,y]=(s,h)
    for (i,k),pairs in sorted(charts.items()):
        valid0=mask(x+56 for x in {z for xy in pairs for z in xy})
        for v in range(2,V+1):
            for u in range(i*v//k+1,isqrt(i*v*v//k)+1):
                if gcd(u,v)!=1: continue
                E=k*u-i*v
                F=i*v*v-k*u*u
                # Clearing denominators, the triple has square roots F,
                # F+2Eu,F+2Ev and difference 4Euv(v-u).
                A=F*F; q=4*E*u*v*(v-u)
                valid=valid0
                for p,tabp in tables:
                    valid&=tabp[q%p][A%p]
                    if valid.bit_count()<2: break
                else:
                    hits=[b-56 for b in bits(valid) if sq(A+q*(b-56))]
                    for xy in combinations(hits,2):
                        if xy not in pairs: continue
                        s,h=pairs.pop(xy)
                        a=A-h*q
                        assert q>0 and all(sq(a+q*t) for t in s)
                        known[s]=(q,a)
                if not pairs: break
            if not pairs: break

search(wanted|core,220)
print("Five-shapes with explicit witnesses after first pass:",len(known),flush=True)
search(core|{s for s in wanted if s[-1]<=18},1300)
print("After deeper small-span/seed pass:",len(known),flush=True)
for s in targets:
    for b in (s,rev(s)):
        print("Seed",b,"witnessed five-subsets (omitted index, q,a on original seed coordinates):",
              [(b[j],q*g,a-q*w[0]) for j in range(6) for w in [b[:j]+b[j+1:]]
               for g in [gcd(*(x-w[0] for x in w))]
               for q0,a0 in [known.get(norm(w),(0,0))] if q0
               for q,a in [(q0,a0*g*g)]])
        for w in combinations(b,5):
            if norm(w) in known:
                q0,a0=known[norm(w)]; g=gcd(*(x-w[0] for x in w))
                q=q0*g; a=a0*g*g-q*w[0]
                assert all(sq(a+q*x) for x in w)
span_hist=Counter()
for m,ss in five.items():
    missing=ss-known.keys()
    span_hist[min((s[-1] for s in missing),default=57)]+=1
print("Smallest primitive five-span lacking an explicit positive-q witness, histogram:",sorted(span_hist.items()))
print("Number certified immune to EVERY valid five-cut of primitive span at most K:",
      [(K,sum(n for k,n in span_hist.items() if k>K)) for K in (8,10,12,14,16,18,20,56)])
print("No historical five-cut membership is inferred from a missing witness.")
```
